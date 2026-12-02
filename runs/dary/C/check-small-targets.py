def extend(parts, lower, remaining, shapes, sizes, d, result):
    if not remaining:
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


def restrict(tree, mask, shapes, sizes):
    if not mask:
        return None
    if not shapes[tree]:
        return ()
    children = []
    for child in shapes[tree]:
        size = sizes[child]
        sub = restrict(child, mask % (1 << size), shapes, sizes)
        mask = mask >> size
        if sub is not None:
            children.append(sub)
    if len(children) == 1:
        return children[0]
    return tuple(sorted(children))


def solve(data):
    d, k, limit = data
    shapes = [[]]
    sizes = [1]
    even_ids = [0, 0]
    rows = []
    masks_seen = 0
    for n in range(2, limit + 1):
        children = []
        extend([], 0, n, shapes, sizes, d, children)
        even_children = []
        for i in range(d):
            size = (n+i) // d
            if size > 0:
                even_children.append(even_ids[size])
        balanced = sorted(even_children)
        start = len(shapes)
        for parts in children:
            tree = len(shapes)
            shapes.append(parts)
            sizes.append(n)
            if parts == balanced:
                even_ids.append(tree)
        if n < k:
            continue
        target = restrict(even_ids[k], (1 << k) - 1, shapes, sizes)
        masks = []
        for mask in range(1, 1 << n):
            count = 0
            bits = mask
            while bits:
                bits = bits & (bits-1)
                count += 1
            if count == k:
                masks.append(mask)
        even_score = -1
        best = -1
        for tree in range(start, len(shapes)):
            score = 0
            for mask in masks:
                if restrict(tree, mask, shapes, sizes) == target:
                    score += 1
            best = max(best, score)
            if tree == even_ids[n]:
                even_score = score
        masks_seen += len(children)*len(masks)
        rows.append([n, len(children), even_score, best])
        if even_score != best:
            return {"failure": rows}
    return {"d": d, "k": k, "rows_n_shapes_even_max": rows, "subsets": masks_seen}
