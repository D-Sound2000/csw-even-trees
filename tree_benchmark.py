"""Trusted regression fixture for the CSW research starter. Python 3.10+."""
import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product


# The empty tuple is a leaf. None means that no leaf survived restriction.
LEAF = ()


def join(left, right):
    return (left, right) if left <= right else (right, left)


@cache
def shapes(size):
    if size == 1:
        return (LEAF,)
    result = []
    for a in range(1, size // 2 + 1):
        b = size - a
        if a == b:
            pairs = combinations_with_replacement(shapes(a), 2)
        else:
            pairs = product(shapes(a), shapes(b))
        result.extend(join(left, right) for left, right in pairs)
    return tuple(result)


@cache
def leaves(tree):
    return 1 if tree == LEAF else leaves(tree[0]) + leaves(tree[1])


@cache
def balanced(size):
    if size == 1:
        return LEAF
    return join(balanced(size // 2), balanced(size - size // 2))


@cache
def restrict(tree, mask):
    if mask == 0:
        return None
    if tree == LEAF:
        return LEAF
    left, right = tree
    split = leaves(left)
    first = restrict(left, mask % (1 << split))
    second = restrict(right, mask >> split)
    if first is None:
        return second
    if second is None:
        return first
    return join(first, second)


# This route takes only sizes. It never constructs a tree or inspects a mask.
@cache
def balanced_count(n, k):
    if k > n:
        return 0
    if k == 1:
        return n
    return split_score(n // 2, n - n // 2, k)


def split_score(a, b, k):
    if k == 1:
        return a + b
    p, q = k // 2, k - k // 2
    total = balanced_count(a, k) + balanced_count(b, k)
    total += balanced_count(a, p) * balanced_count(b, q)
    if p != q:
        total += balanced_count(a, q) * balanced_count(b, p)
    return total


def check():
    # Independent classical unordered full binary tree counts through 10 leaves.
    shape_counts = (1, 1, 1, 2, 3, 6, 11, 23, 46, 98)
    masks_seen = split_cells = hosts_seen = 0
    winners = []
    for n, expected_shapes in enumerate(shape_counts, 1):
        hosts = shapes(n)
        if len(set(hosts)) != expected_shapes or len(hosts) != expected_shapes:
            raise ValueError(f"Shape enumeration failed at n={n}")
        by_split = defaultdict(list)
        for host in hosts:
            counts = Counter(restrict(host, mask) for mask in range(1, 1 << n))
            hosts_seen += 1
            masks_seen += (1 << n) - 1
            if n == 1:
                if counts != {LEAF: 1}:
                    raise ValueError("Leaf boundary failed")
                continue
            a = min(leaves(host[0]), leaves(host[1]))
            for k in range(1, n + 1):
                by_split[k, a].append(counts[balanced(k)])
        for (k, a), scores in by_split.items():
            reduced = split_score(a, n - a, k)
            if max(scores) != reduced:
                raise ValueError(f"Split maximum differs at n={n}, k={k}, a={a}")
            split_cells += 1
            if n == 10 and k == 8 and reduced == balanced_count(n, k):
                winners.append([a, n - a, reduced, scores.count(reduced)])
    winners.sort()
    if winners != [[4, 6, 9, 1], [5, 5, 9, 1]]:
        raise ValueError(f"Unexpected tie result {winners}")
    scores = [split_score(a, 7 - a, 6) for a in (1, 2, 3)]
    if scores != [1, 0, 4]:
        raise ValueError(f"False smoothing rule went undetected: {scores}")
    return {"host_shapes": hosts_seen, "nonempty_subsets": masks_seen,
            "fixed_split_maxima_checked": split_cells, "n_limit": 10,
            "n10_k8_winners_a_b_score_shapes": winners,
            "n7_k6_scores_for_a_1_2_3": scores}


if __name__ == "__main__":
    print(json.dumps(check(), indent=2))
