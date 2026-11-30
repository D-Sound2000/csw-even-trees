import json
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Experiments(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)

    def run_code(self, source, data=None, *args):
        path = self.directory / "trial.py"
        path.write_text(source)
        return subprocess.run([sys.executable, str(ROOT / "execute.py"), str(path), *args],
                              input=json.dumps(data), capture_output=True, text=True, timeout=5)

    def test_portable_exact_result(self):
        code = """
def divisible(n, k):
    return n % k == 0

def solve(data):
    vals = []
    for x in range(1, data["n"] + 1):
        if divisible(x, 3) or x == 2:
            vals.append(x ** 3)
    inverse = {}
    for i, x in enumerate(vals):
        inverse[x] = i
    return {"values": vals, "index": inverse[27], "total": sum([x for x in vals if x > 0])}
"""
        result = self.run_code(code, {"n": 10})
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout), {"values": [8, 27, 216, 729], "index": 1, "total": 980})

    def test_capability_denials(self):
        for statement in ("import os", "open('x','w')", "return data.__class__",
                          "return __import__('socket')", "return eval('1 + 1')",
                          "return (1).__class__.__mro__", "return 5 / 2"):
            with self.subTest(statement=statement):
                r = self.run_code("def solve(data):\n    " + statement)
                self.assertNotEqual(r.returncode, 0)
                self.assertFalse(r.stdout)

    def test_resource_denials(self):
        for code, args in [("return [0] * (10 ** 9)", []),
                           ("return 3 ** (10 ** 8)", []),
                           ("while True:\n        pass", ["--steps", "150"]),
                           ("return 2", ["--deadline", str(time.time() - 1)]),
                           ("return 2", ["--seconds", "0.00001"]),
                           ("a = []\n    a.append(a)\n    return a", [])]:
            with self.subTest(code=code):
                r = self.run_code("def solve(data):\n    " + code, {}, *args)
                self.assertNotEqual(r.returncode, 0)
                self.assertFalse(r.stdout)

    def test_pending_run_refuses_work(self):
        run_dir = self.directory / "pending"
        proc = subprocess.run([sys.executable, str(ROOT / "ledger.py"), str(run_dir), "init", "example", "source"],
                              capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        r = self.run_code("def solve(data):\n    return 2", {}, "--run-dir", str(run_dir))
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("proposed", r.stderr)

    def test_running_job_stops_after_pause(self):
        run_dir = self.directory / "active"
        def ledger(*args):
            r = subprocess.run([sys.executable, str(ROOT / "ledger.py"), str(run_dir), *args],
                               capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stderr)
        ledger("init", "fixture", "source")
        (run_dir / "interpretation.md").write_text("Fixture interpretation")
        (run_dir / "permission.md").write_text("Synthetic test authorization")
        ledger("approve-target", "interpretation.md", "permission.md")
        script = self.directory / "long.py"
        script.write_text("def solve(data):\n    while True:\n        x = 3 ** 2050\n")
        # This stream is closed before pause. The computation will run until an
        # external ledger transition or a resource limit interrupts it.
        with tempfile.TemporaryFile() as stdin:
            stdin.write(b"null")
            stdin.seek(0)
            job = subprocess.Popen([sys.executable, str(ROOT / "execute.py"), str(script), "--run-dir",
                                    str(run_dir), "--steps", "2000000", "--seconds", "5"],
                                   stdin=stdin, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
            try:
                time.sleep(0.15)
                ledger("pause", "test interruption")
                out, err = job.communicate(timeout=2)
                self.assertNotEqual(job.returncode, 0)
                self.assertEqual(out, "")
                self.assertIn("paused", err)
            finally:
                if job.poll() is None:
                    job.kill()
                    job.wait()

    def test_exact_type_predicates(self):
        code = """
def solve(data):
    return [type(data) is dict, type(data["flag"]) is int, type(data["flag"]) is bool,
            type(data["list"]) is not list, type(data["number"]) is int, type(data["s"]) is str]
"""
        r = self.run_code(code, {"flag": True, "list": [], "number": 1, "s": "x"})
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout), [True, False, True, False, True, True])

    def test_no_exposed_classes_or_invented_arities(self):
        for expr in ["type(data)", "type(data).__bases__", "type(data) is object",
                     "enumerate()", "sorted()", "type(data, data) is dict"]:
            with self.subTest(expr=expr):
                r = self.run_code("def solve(data):\n    return " + expr, {})
                self.assertNotEqual(r.returncode, 0)
                self.assertFalse(r.stdout)
        r = self.run_code("def solve(data):\n    int = 1\n    return type(1) is int", {})
        self.assertNotEqual(r.returncode, 0)

    def test_mutation_aliases_and_single_pass_enumeration(self):
        code = """
def solve(data):
    xs = [1]
    alias = xs
    xs += [2]
    xs *= 2
    indices = enumerate(xs)
    out = []
    for i, val in indices:
        out.append([i, val])
    for i, val in indices:
        out.append(100)
    return [alias, out]
"""
        r = self.run_code(code)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(r.stdout), [[1, 2, 1, 2], [[0, 1], [1, 2], [2, 1], [3, 2]]])
