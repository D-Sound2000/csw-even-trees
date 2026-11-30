def extend(parts, lower, remaining, shapes, sizes, d, result):
    if remaining == 0:
        if len(parts) >= 2:
            result.append(parts)
        return
    if len(parts) >= d:
        return
    for child in range(lower, len(shapes)):
        size = sizes[child]
        if size > remaining:
            break
        extend(parts + [child], child, remaining - size, shapes, sizes, d, result)


def leaf_paths(tree, shapes, prefix, result):
    if not shapes[tree]:
        result.append(prefix)
        return
    for i, child in enumerate(shapes[tree]):
        leaf_paths(child, shapes, prefix + [i], result)


def common_depth(p, q):
    j = 0
    while p[j] == q[j]:
        j += 1
    return j


def star_count(tree, shapes):
    paths = []
    leaf_paths(tree, shapes, [], paths)
    count = 0
    for i in range(len(paths)):
        for j in range(i):
            a = common_depth(paths[i], paths[j])
            for k in range(j):
                if common_depth(paths[j], paths[k]) == a and common_depth(paths[i], paths[k]) == a:
                    count += 1
    return count


def solve(data):
    d, limit = data
    shapes = [[]]
    sizes = [1]
    rows = []
    even_ids = [0, 0]
    triples = 0
    for n in range(2, limit + 1):
        children = []
        extend([], 0, n, shapes, sizes, d, children)
        even_children = []
        for j in range(d):
            size = (n + j) // d
            if size > 0:
                even_children.append(even_ids[size])
        balanced = sorted(even_children)
        even_score = -1
        best = -1
        for parts in children:
            tree = len(shapes)
            sizes.append(n)
            shapes.append(parts)
            score = star_count(tree, shapes)
            best = max(best, score)
            if parts == balanced:
                even_ids.append(tree)
                even_score = score
        triples += len(children) * n * (n-1) * (n-2) // 6
        rows.append([n, len(children), even_score, best])
        if even_score != best:
            return {"failure": rows}
    return {"d": d, "columns": ["leaves", "host shapes", "even copies", "maximum copies"], "rows": rows, "leaf triples": triples}
