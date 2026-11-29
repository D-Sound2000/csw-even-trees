"""Run a pure mathematical solve(data) function on bounded JSON, without executing Python bytecode from the script.

Usage: python3 execute.py experiment.py --seconds 10 [--deadline EPOCH] < input.json
The public CLI runs the interpreter in a disposable child with a wall timeout.
"""

import argparse
import ast
import json
import math
import operator
import os
import subprocess
import sys
import time
from pathlib import Path

MAX_BYTES = 131072
MAX_ITEMS = 4096
MAX_BITS = 4096
MAX_ALLOC = 250000
MAX_STEPS = 2000000


class Refused(ValueError):
    """An unsupported operation, invalid input or exhausted budget."""


class Flow(Exception):
    def __init__(self, kind, value=None):
        self.kind = kind
        self.value = value


def require(ok, message):
    if not ok:
        raise Refused(message)


def integer(x):
    return type(x) in (int, bool)


def small_int(x):
    require(integer(x) and x.bit_length() <= MAX_BITS, "integer bound exceeded")
    return x


def json_tree(value):
    """Bound transport size including repeated references. Reject cycles and lossy types."""
    units = 0

    def visit(item, depth):
        nonlocal units
        units += 1
        require(units <= MAX_BYTES and depth <= 48, "JSON tree too large or too deep")
        if item is None:
            return
        if integer(item):
            units += 1 + item.bit_length() // 3
            small_int(item)
        elif type(item) is str:
            require(len(item) <= MAX_ITEMS, "string bound exceeded")
            units += len(item)
        elif type(item) in (list, tuple, dict):
            require(len(item) <= MAX_ITEMS, "container bound exceeded")
            if type(item) is dict:
                for k, v in item.items():
                    require(type(k) is str, "JSON object keys must be strings")
                    visit(k, depth + 1)
                    visit(v, depth + 1)
            else:
                for v in item:
                    visit(v, depth + 1)
        else:
            raise Refused("expected exact JSON data")

    visit(value, 0)
    require(units <= MAX_BYTES, "JSON transport bound exceeded")


TYPE_NAMES = {"int": int, "bool": bool, "str": str, "list": list, "tuple": tuple,
              "dict": dict, "set": set, "range": range}
BUILTIN_NAMES = set(TYPE_NAMES) | {"type", "sorted", "enumerate", "abs", "len", "all", "any", "sum", "min", "max"}


CMP = {ast.Eq: operator.eq, ast.NotEq: operator.ne, ast.Lt: operator.lt,
       ast.LtE: operator.le, ast.Gt: operator.gt, ast.GtE: operator.ge,
       ast.In: lambda a, b: a in b, ast.NotIn: lambda a, b: a not in b,
       ast.Is: operator.is_, ast.IsNot: operator.is_not}
BIN = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
       ast.FloorDiv: operator.floordiv, ast.Mod: operator.mod, ast.Pow: operator.pow,
       ast.BitAnd: operator.and_, ast.BitOr: operator.or_, ast.BitXor: operator.xor,
       ast.LShift: operator.lshift, ast.RShift: operator.rshift}


class Interpreter:
    """All names resolve to local data. Only the operations below have capabilities."""

    def __init__(self, source, steps):
        tree = ast.parse(source)
        # Compile for scope/syntax checks (e.g. duplicate arguments), then discard.
        # Only the interpreter below executes experiment operations.
        compile(tree, "<experiment>", "exec")
        self.func = {}
        self.steps = steps
        self.alloc = 0
        self.depth = 0
        for node in tree.body:
            require(isinstance(node, ast.FunctionDef), "top level permits only function definitions")
            args = node.args
            require(not (node.decorator_list or args.vararg or args.kwarg or args.kwonlyargs
                         or args.defaults or args.posonlyargs or node.returns
                         or any(a.annotation for a in args.args)), "use simple positional functions")
            require(not getattr(node, "type_params", []), "generic declarations unsupported")
            require(node.name not in self.func and node.name not in BUILTIN_NAMES, "duplicate or reserved function name")
            self.func[node.name] = node
        blocked = BUILTIN_NAMES | self.func.keys()
        for node in ast.walk(tree):
            if isinstance(node, ast.arg):
                require(node.arg not in blocked, "argument shadows a reserved name")
            elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
                require(node.id not in blocked, "assignment shadows a reserved name")

    def tick(self, n=1):
        self.steps -= n
        require(self.steps >= 0, "instruction budget exhausted")

    def reserve(self, count):
        require(0 <= count <= MAX_ITEMS, "container bound exceeded")
        self.alloc += count + 1
        require(self.alloc <= MAX_ALLOC, "allocation budget exhausted")

    def call(self, name, values):
        fn = self.func[name]
        require(len(values) == len(fn.args.args), "wrong function arity")
        self.depth += 1
        require(self.depth <= 40, "call depth exceeded")
        env = dict(zip((a.arg for a in fn.args.args), values))
        try:
            self.block(fn.body, env)
        except Flow as flow:
            require(flow.kind == "return", "loop control outside loop")
            return flow.value
        finally:
            self.depth -= 1

    def assign(self, target, value, env):
        if isinstance(target, ast.Name):
            env[target.id] = value
        elif isinstance(target, (ast.Tuple, ast.List)):
            require(len(target.elts) == len(value), "unpacking length mismatch")
            for t, v in zip(target.elts, value):
                self.assign(t, v, env)
        elif isinstance(target, ast.Subscript):
            seq, key = self.expr(target.value, env), self.expr(target.slice, env)
            require(type(seq) in (list, dict) and not isinstance(key, slice), "invalid item assignment")
            if type(seq) is dict and key not in seq:
                require(len(seq) < MAX_ITEMS, "container bound exceeded")
                self.reserve(1)
            seq[key] = value
        else:
            raise Refused("unsupported assignment target")

    def block(self, nodes, env):
        for n in nodes:
            self.tick()
            if isinstance(n, ast.Return):
                raise Flow("return", self.expr(n.value, env) if n.value else None)
            if isinstance(n, ast.Assign):
                value = self.expr(n.value, env)
                for t in n.targets:
                    self.assign(t, value, env)
            elif isinstance(n, ast.AugAssign):
                require(isinstance(n.target, ast.Name), "augmented assignment requires a local variable")
                left, right = env[n.target.id], self.expr(n.value, env)
                if type(left) is list and isinstance(n.op, ast.Add):
                    self.reserve(len(left) + len(right))
                    left += right
                elif type(left) is list and isinstance(n.op, ast.Mult):
                    require(integer(right), "invalid sequence multiplier")
                    self.reserve(len(left) * max(0, right))
                    left *= min(MAX_ITEMS, max(0, right))
                else:
                    env[n.target.id] = self.binary(n.op, left, right)
            elif isinstance(n, ast.If):
                self.block(n.body if self.expr(n.test, env) else n.orelse, env)
            elif isinstance(n, (ast.For, ast.While)):
                require(not n.orelse, "loop else unsupported")
                values = iter(self.expr(n.iter, env)) if isinstance(n, ast.For) else None
                while True:
                    self.tick()
                    if values is not None:
                        try:
                            item = next(values)
                        except StopIteration:
                            break
                        self.assign(n.target, item, env)
                    elif not self.expr(n.test, env):
                        break
                    try:
                        self.block(n.body, env)
                    except Flow as flow:
                        if flow.kind == "break":
                            break
                        if flow.kind != "continue":
                            raise
            elif isinstance(n, (ast.Break, ast.Continue)):
                raise Flow("break" if isinstance(n, ast.Break) else "continue")
            elif isinstance(n, ast.Expr):
                self.expr(n.value, env)
            elif not isinstance(n, ast.Pass):
                raise Refused("unsupported statement: " + type(n).__name__)

    def binary(self, op, a, b):
        if isinstance(op, (ast.Add, ast.Mult)) and type(a) in (list, tuple, str):
            if isinstance(op, ast.Add):
                require(type(b) is type(a), "invalid sequence addition")
                self.reserve(len(a) + len(b))
                return a + b
            require(integer(b), "invalid sequence multiplier")
            self.reserve(len(a) * max(b, 0))
            return a * min(MAX_ITEMS, max(0, b))
        if isinstance(op, ast.Mult) and integer(a) and type(b) in (list, tuple, str):
            return self.binary(op, b, a)
        require(integer(a) and integer(b) and type(op) in BIN, "expected exact integer operator")
        if isinstance(op, ast.Pow):
            require(0 <= b <= MAX_BITS and
                    (abs(a) <= 1 or (abs(a).bit_length() - 1) * b < MAX_BITS), "power bound exceeded")
        if isinstance(op, (ast.LShift, ast.RShift)):
            require(0 <= b <= MAX_BITS, "shift bound exceeded")
        return small_int(BIN[type(op)](a, b))

    def expr(self, n, env):
        self.tick()
        ev = lambda x: self.expr(x, env)
        if isinstance(n, ast.Constant):
            json_tree(n.value)
            return n.value
        if isinstance(n, ast.Name):
            return env[n.id]
        if isinstance(n, (ast.List, ast.Tuple, ast.Set)):
            self.reserve(len(n.elts))
            ctor = {ast.List: list, ast.Tuple: tuple, ast.Set: set}[type(n)]
            return ctor(ev(x) for x in n.elts)
        if isinstance(n, ast.Dict):
            self.reserve(len(n.keys))
            return {ev(k): ev(v) for k, v in zip(n.keys, n.values)}
        if isinstance(n, ast.BinOp):
            return self.binary(n.op, ev(n.left), ev(n.right))
        if isinstance(n, ast.UnaryOp):
            x = ev(n.operand)
            if isinstance(n.op, ast.Not):
                return not x
            require(integer(x), "expected integer")
            return small_int({ast.UAdd: operator.pos, ast.USub: operator.neg, ast.Invert: operator.invert}[type(n.op)](x))
        if isinstance(n, ast.BoolOp):
            for node in n.values:
                x = ev(node)
                if isinstance(n.op, ast.And) != bool(x):
                    break
            return x
        if isinstance(n, ast.IfExp):
            return ev(n.body if ev(n.test) else n.orelse)
        if isinstance(n, ast.Compare):
            # Recognize a predicate syntactically. Class objects never enter user expressions.
            left = n.left
            if (isinstance(left, ast.Call) and isinstance(left.func, ast.Name)
                    and left.func.id == "type"):
                require(len(left.args) == 1 and not left.keywords and len(n.ops) == 1
                        and isinstance(n.ops[0], (ast.Is, ast.IsNot))
                        and isinstance(n.comparators[0], ast.Name)
                        and n.comparators[0].id in TYPE_NAMES, "use type(value) is [not] a supported type")
                same = type(ev(left.args[0])) is TYPE_NAMES[n.comparators[0].id]
                return same if isinstance(n.ops[0], ast.Is) else not same
            a = ev(n.left)
            for op, node in zip(n.ops, n.comparators):
                b = ev(node)
                if isinstance(op, (ast.Is, ast.IsNot)):
                    require(b is None or type(b) is bool, "identity tests require None or a boolean on the right")
                if not CMP[type(op)](a, b):
                    return False
                a = b
            return True
        if isinstance(n, ast.Subscript):
            obj = ev(n.value)
            key = ev(n.slice)
            if isinstance(key, slice):
                self.reserve(len(range(*key.indices(len(obj)))))
            return obj[key]
        if isinstance(n, ast.Slice):
            return slice(*(ev(x) if x else None for x in (n.lower, n.upper, n.step)))
        if isinstance(n, (ast.ListComp, ast.SetComp)):
            require(len(n.generators) == 1 and not n.generators[0].is_async, "one generator permitted")
            g = n.generators[0]
            scope = env.copy()
            out = [] if isinstance(n, ast.ListComp) else set()
            for value in ev(g.iter):
                self.tick()
                self.assign(g.target, value, scope)
                if all(self.expr(test, scope) for test in g.ifs):
                    self.reserve(1)
                    require(len(out) < MAX_ITEMS, "container bound exceeded")
                    item = self.expr(n.elt, scope)
                    if type(out) is list:
                        out.append(item)
                    else:
                        out.add(item)
            return out
        if isinstance(n, ast.Call):
            require(not n.keywords, "positional calls only")
            if isinstance(n.func, ast.Name):
                args = [ev(x) for x in n.args]
                if n.func.id in self.func:
                    return self.call(n.func.id, args)
                return self.builtin(n.func.id, args)
            if isinstance(n.func, ast.Attribute):
                obj, method = ev(n.func.value), n.func.attr
                args = [ev(x) for x in n.args]
                if type(obj) is list and method == "append" and len(args) == 1:
                    require(len(obj) < MAX_ITEMS, "container bound exceeded")
                    self.reserve(1)
                    return obj.append(args[0])
                if type(obj) is set and method == "add" and len(args) == 1:
                    require(len(obj) < MAX_ITEMS, "container bound exceeded")
                    self.reserve(1)
                    return obj.add(args[0])
                if type(obj) is dict and method == "get" and 1 <= len(args) <= 2:
                    return obj.get(*args)
        raise Refused("unsupported expression: " + type(n).__name__)

    def builtin(self, name, args):
        if name == "range":
            seq = range(*args)
            require(len(seq) <= MAX_ITEMS, "range bound exceeded")
            return seq
        if name in ("sorted", "list", "tuple", "set", "enumerate"):
            required = 1 if name in ("sorted", "enumerate") else 0
            require(required <= len(args) <= 1, "wrong arity")
            seq = args[0] if args else ()
            self.reserve(len(seq))
            if name == "enumerate":
                return enumerate(seq)
            return {"sorted": sorted, "list": list, "tuple": tuple, "set": set}[name](seq)
        if name == "dict" and not args:
            return {}
        if name in ("abs", "bool", "len", "all", "any") and len(args) == 1:
            return {"abs": abs, "bool": bool, "len": len, "all": all, "any": any}[name](args[0])
        if name == "sum" and len(args) == 1:
            require(all(integer(v) for v in args[0]), "sum expects integers")
            return small_int(sum(args[0]))
        if name in ("min", "max") and args:
            return (min if name == "min" else max)(*args)
        raise Refused("unsupported function: " + name)


def worker():
    source, data, steps, seconds = json.loads(sys.stdin.buffer.read(2 * 1024 * 1024))
    # The language lacks operating-system capabilities on every host. Add Unix CPU
    # enforcement as a second ceiling, including expensive builtin operations.
    if os.name == "posix":
        import resource
        limit = max(1, math.ceil(seconds))
        _, hard = resource.getrlimit(resource.RLIMIT_CPU)
        if hard != resource.RLIM_INFINITY:
            limit = min(hard, limit)
        resource.setrlimit(resource.RLIMIT_CPU, (limit, limit))
    json_tree(data)
    result = Interpreter(source, steps).call("solve", [data])
    json_tree(result)
    encoded = json.dumps(result, ensure_ascii=True, allow_nan=False, separators=(",", ":"))
    require(len(encoded) <= MAX_BYTES, "result exceeds transport limit")
    print(encoded)


def live_window(run_dir, expected_serial=None):
    """Call the same locked guard used by the coordinator, including clock accounting."""
    import ledger

    state = ledger.run(argparse.Namespace(run_dir=run_dir, command="guard"))
    serial = state.get("window_serial", 0)
    require(expected_serial is None or expected_serial == serial, "original research window closed")
    return state["deadline_epoch"], serial


def supervise(request, seconds, deadline, run_dir, serial):
    # Check elapsed wall budget on a monotonic clock even if system time is adjusted.
    wait = seconds if deadline is None else min(seconds, deadline - time.time())
    require(wait > 0, "checkpoint deadline expired")
    stop = time.monotonic() + wait
    child = subprocess.Popen([sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--worker"],
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env={})
    try:
        while True:
            remaining = stop - time.monotonic()
            require(remaining > 0, "wall budget exhausted")
            try:
                out, err = child.communicate(input=request, timeout=min(remaining, 0.25) if run_dir else remaining)
                break
            except subprocess.TimeoutExpired:
                request = None  # communicate resumes the same pipe transfer on retry
                if run_dir:
                    live_window(run_dir, serial)
        if run_dir:
            live_window(run_dir, serial)
        if deadline is not None:
            require(time.time() < deadline, "checkpoint deadline expired")
        require(time.monotonic() <= stop, "wall budget exhausted")
        if child.returncode:
            raise Refused(err.decode("utf-8", "replace")[:500].strip() or "worker exceeded resource limit")
        return out
    finally:
        if child.poll() is None:
            child.kill()
        child.communicate()


def main():
    if sys.argv[1:] == ["--worker"]:
        worker()
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("script", type=Path)
    parser.add_argument("--seconds", type=float, default=10)
    parser.add_argument("--deadline", type=float, help="absolute POSIX deadline from the active ledger")
    parser.add_argument("--steps", type=int, default=250000)
    parser.add_argument("--run-dir", type=Path, help="use for live investigation: enforce persisted checkpoint and pause")
    a = parser.parse_args()
    serial = None
    if a.run_dir:
        active_deadline, serial = live_window(a.run_dir)
        a.deadline = min(active_deadline, a.deadline) if a.deadline is not None else active_deadline
    require(math.isfinite(a.seconds) and 0 < a.seconds <= 300, "seconds must be in (0, 300]")
    require(0 < a.steps <= MAX_STEPS, "step limit out of bounds")
    if a.deadline is not None:
        require(math.isfinite(a.deadline) and a.deadline > time.time(), "checkpoint deadline expired")
    with a.script.open("rb") as f:
        source = f.read(MAX_BYTES + 1)
    raw = sys.stdin.buffer.read(MAX_BYTES + 1)
    require(len(raw) <= MAX_BYTES and len(source) <= MAX_BYTES, "source or input too large")
    def unique_pairs(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), "duplicate JSON object key")
        return obj

    data = json.loads(raw, object_pairs_hook=unique_pairs)
    request = json.dumps([source.decode("utf-8"), data, a.steps, a.seconds]).encode()
    sys.stdout.buffer.write(supervise(request, a.seconds, a.deadline, a.run_dir, serial))


if __name__ == "__main__":
    try:
        main()
    except (ArithmeticError, LookupError, TypeError, ValueError, OSError, RecursionError,
            subprocess.TimeoutExpired, SyntaxError) as exc:
        print(str(exc)[:500], file=sys.stderr)
        sys.exit(1)
