#!/usr/bin/env python3
"""Exact checks of the small proper subreduct and the single-entry change.

Includes a census through cardinality four. Labels 0,1 are distinguished at
sizes at least two; multiplication need not commute in the census. No bound
on the size of a possible ambient algebra is used to infer a negative answer.
"""

from collections import Counter
from itertools import combinations_with_replacement, product
import json

if not __debug__:
    raise SystemExit("Run Python without optimization.")


def order(A):
    """The natural order from the source table, not a target order."""
    return {(i, j) for i, row in enumerate(A) for j in row}


def defects(A):
    E = range(len(A))
    le = order(A)
    missing = []
    for x, y in product(E, repeat=2):
        candidates = [z for z in E if (x, A[y][z]) in le]
        if not any(all((u, v) in le for v in candidates) for u in candidates):
            missing.append((x, y))
    return missing


def census(n):
    """All associative naturally ordered unital semiring tables.

    By renaming, fix zero, one, symmetry of addition, and the unit and
    annihilator rows and columns. Only after checking addition and order
    do we fill the remaining multiplication square.
    """
    D = range(n)
    triples = list(product(D, repeat=3))
    free_add = list(combinations_with_replacement(range(1, n), 2))
    free_mul = list(product(range(2, n), repeat=2))
    A = [[i+j if not i*j else -1 for j in D] for i in D]
    M = [[i*j if min(i, j)<2 else -1 for j in D] for i in D]
    for entries in product(D, repeat=len(free_add)):
        for (i, j), w in zip(free_add, entries):
            A[i][j] = A[j][i] = w
        if any(A[A[i][j]][k] != A[i][A[j][k]] for i, j, k in triples):
            continue
        le = order(A)
        if any(i != j and (j, i) in le for i, j in le):
            continue
        without = defects(A)
        for rest in product(D, repeat=len(free_mul)):
            for (i, j), w in zip(free_mul, rest):
                M[i][j] = w
            if any(M[M[i][j]][k] != M[i][M[j][k]]
                   or M[i][A[j][k]] != A[M[i][j]][M[i][k]]
                   or M[A[j][k]][i] != A[M[j][i]][M[k][i]]
                   for i, j, k in triples):
                continue
            yield tuple(map(tuple, A)), tuple(map(tuple, M)), without


def canonical(A, M):
    """Rename the diamond to 0,1,a,t with t the natural-order maximum."""
    t, = (j for j in range(4) if all(j in row for row in A))
    a, = set(range(4)) - {0, 1, t}
    p = [0, 1, a, t]

    def relabel(T):
        return tuple(tuple(p.index(T[i][j]) for j in p) for i in p)

    return relabel(A), relabel(M)


def model(double, square):
    """Use labels 0,1,a=2,t=3; vary a+a and a*a only as indicated."""
    return (((0, 1, 2, 3),
             (1, 3, 3, 3),
             (2, 3, double, 3),
             (3, 3, 3, 3)),
            ((0, 0, 0, 0),
             (0, 1, 2, 3),
             (0, 2, square, double),
             (0, 3, double, 3)))


def ambient(k):
    """Coordinates capped at k and 2, for k=1 or 2."""
    U = list(product(range(k+1), range(3)))

    def add(x, y):
        return min(k, x[0]+y[0]), min(2, x[1]+y[1])

    def mul(x, y):
        return min(k, x[0]*y[0]), min(2, x[1]*y[1])

    def sub(x, y):
        return max(0, x[0]-y[0]), max(0, x[1]-y[1])

    le = {(x, add(x, y)) for x, y in product(U, repeat=2)}
    for x, y, z in product(U, repeat=3):
        assert add(x, y) in U and mul(x, y) in U and sub(x, y) in U
        assert add(x, (0, 0)) == x and mul(x, (1, 1)) == x and mul(x, (0, 0)) == (0, 0)
        assert add(x, y) == add(y, x) and mul(x, y) == mul(y, x)
        assert add(add(x, y), z) == add(x, add(y, z))
        assert mul(mul(x, y), z) == mul(x, mul(y, z))
        assert mul(add(x, y), z) == add(mul(x, z), mul(y, z))
        assert ((x, y) in le) == (x[0] <= y[0] and x[1] <= y[1])
        assert ((sub(x, y), z) in le) == ((x, add(y, z)) in le)

    A, M = model(k+1, 2)
    f = [(0, 0), (1, 1), (k-1, 2), (k, 2)]
    assert len(set(f)) == 4
    for i, j in product(range(4), repeat=2):
        assert add(f[i], f[j]) == f[A[i][j]]
        assert mul(f[i], f[j]) == f[M[i][j]]
    assert (2, 1) in defects(A)
    assert sub(f[2], f[1]) == (0, 1) and (0, 1) not in f
    extra = [(i, j) for i, j in product(range(4), repeat=2)
             if (f[i], f[j]) in le and (i, j) not in order(A)]
    assert extra == ([] if k == 1 else [(1, 2)])
    return {"ambient_card": len(U), "residual_triples": len(U)**3,
            "image": f, "extra_comparisons": extra, "missing_residuals": defects(A)}


def main():
    counts = {}
    classes = Counter()
    for n in range(1, 5):
        total = bad = 0
        for A, M, failures in census(n):
            total += 1
            if failures:
                assert n == 4
                classes[canonical(A, M)] += 1
                bad += 1
        counts[str(n)] = {"total": total, "without_internal_monus": bad}
    assert [counts[str(n)]["total"] for n in range(1, 5)] == [1, 1, 4, 57]
    assert classes == Counter({model(r, s): 2 for r, s in
                               [(2, 0), (2, 2), (3, 1), (3, 2), (3, 3)]})
    A, M = model(3, 1)
    B, N = model(3, 2)
    assert A == B
    changes = [(i, j) for i, j in product(range(4), repeat=2) if M[i][j] != N[i][j]]
    assert changes == [(2, 2)] and M[2][2] == 1 and N[2][2] == 2
    print(json.dumps({"census": counts, "without_internal_up_to_relabeling": len(classes),
                      "changed_entries": changes, "proper": ambient(1), "twin": ambient(2)},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
