def product_ratios(entries, need):
    coeff = [0]*(need+1)
    coeff[0] = 1
    for a, b in entries:
        for j in range(need, 0, -1):
            coeff[j] = a * coeff[j] + b * coeff[j-1]
        coeff[0] = coeff[0] * a
    return coeff[need]


def root_score(parts, counts, d, k):
    entries = []
    branch_score = 0
    if k <= d:
        for a in parts:
            entries.append([1, a])
            branch_score += counts[a]
        return branch_score + product_ratios(entries, k)
    for a in parts:
        entries.append([a, a*(a-1)//2])
        branch_score += counts[a]
    return branch_score + product_ratios(entries, k-d)


def solve(data):
    d, limit = data
    first_diffs = 0
    second_diffs = 0
    additive_cells = 0
    for k in range(3, 2*d+1):
        f = [0,0]
        for n in range(2, limit+3):
            parts = [(n+i)//d for i in range(d)]
            f.append(root_score(parts, f, d, k))
        u = [f[j+1]-f[j] for j in range(limit+2)]
        w = [u[j+1]-u[j] for j in range(limit+1)]
        for n in range(limit+1):
            q = n//d
            r = n%d
            sib = [q+int(i<r) for i in range(d-1)]
            rest = [q+int(i<r) for i in range(d-2)]
            if k <= d:
                predicted_u = u[q] + product_ratios([[1,a] for a in sib], k-1)
                if r == d-1:
                    predicted_w = w[q]
                else:
                    predicted_w = product_ratios([[1,a] for a in rest], k-2)
                ceil_arg = (n+d-1)//d
                envelope = product_ratios([[1,ceil_arg]]*(d-2), k-2)
            else:
                predicted_u = u[q] + product_ratios([[1,q]] + [[a,a*(a-1)//2] for a in sib], k-d)
                if r == d-1:
                    predicted_w = w[q] + product_ratios([[0,1]] + [[q+1,q*(q+1)//2]]*(d-1), k-d)
                else:
                    predicted_w = product_ratios([[1,q]]*2 + [[a,a*(a-1)//2] for a in rest], k-d)
                ceil_arg = (n+d-1)//d
                envelope = product_ratios([[1,ceil_arg]]*2 + [[ceil_arg,ceil_arg*(ceil_arg-1)//2]]*(d-2), k-d)
            if predicted_u != u[n] or predicted_w != w[n] or w[n] < 0 or w[n] > envelope:
                return {"increment_failure": [d,k,n,predicted_u,u[n],predicted_w,w[n],envelope]}
            first_diffs += 1
            second_diffs += 1
            for a in range(n//2+1):
                if u[a]+u[n-a] > u[n]:
                    return {"additivity_failure": [d,k,n,a]}
                additive_cells += 1
    return {"d": d, "k_range": [3,2*d], "n_range": [0,limit], "first_differences": first_diffs, "second_difference_and_envelope": second_diffs, "additive_pairs": additive_cells}
