#!/usr/bin/env python3
"""Exact scalar elimination for a *fixed sample*, not a global decision test.

Only integer weights on sample words are enumerated. One directed graph at
each round handles every other column. The input labels are integer codes,
zero and one distinguished. No external solver or ambient semiring is used.
"""
from itertools import product

from matrix import accept, diamond, name, owe, plus, source

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

O, I = name(0), name(1)


def graph(s, add, mul, comm, R):
    """Implication arcs for a fixed relation on the sample."""
    edges = set()

    def eq(u, v):
        edges.update(((u, v), (v, u)))

    eq(I, ())
    for x in s:
        eq(O+x, O)
        eq(x+O, O)
    for x, y in product(s, repeat=2):
        if comm:
            eq(x+y, y+x)
        if (x, y) in R:
            edges.add((plus(x, owe(y, x)), y))
        if source(x) is not None and source(y) is not None:
            i, j = source(x), source(y)
            eq(name(add(i, j)), plus(x, y))
            eq(name(mul(i, j)), x+y)
        for z in s:
            eq(plus(plus(x, y), z), plus(x, plus(y, z)))
            eq(x+plus(y, z), plus(x+y, x+z))
            eq(plus(x, y)+z, plus(x+z, y+z))
            if (x, y) in R:
                edges.update(((x+z, y+z), (z+x, z+y)))
            d, p = owe(x, y), plus(y, z)
            if d in s and p in s:
                if (d, z) in R:
                    edges.add((x, p))
                if (x, p) in R:
                    edges.add((d, z))
    return edges


def closure(edges, base):
    """Cache paths from prescribed columns through all output-only columns."""
    out = {}
    for x, y in edges:
        out.setdefault(x, set()).add(y)
    reached = {}
    for x in base:
        seen = {x}
        todo = [x]
        while todo:
            z = todo.pop()
            for y in out.get(z, ()):
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        reached[x] = seen
    return reached


def direct(s, add, mul, comm, R, c, w):
    """Independent original scalar checks, deliberately no path computation.

    For tiny samples, branch on demand for *every* unresolved output bit.
    Outputs not in the sample are only inspected through their hit bits.
    """
    hit = {u: (w[u] == c) for u in s}
    hit[O] = (c == 0)

    def bit(u):
        return True if c == 0 else hit[u]

    def valid():
        if w.get(O, 0) != 0 or any(w[x] > w[y] for x, y in R):
            return False
        for x, y in product(s, repeat=2):
            if bit(plus(x, y)) != (c <= w[x]+w[y]):
                return False
        if bit(I) != bit(()):
            return False
        for x in s:
            if bit(O+x) != bit(O) or bit(x+O) != bit(O):
                return False
        for x, y in product(s, repeat=2):
            if source(x) is not None and source(y) is not None:
                i, j = source(x), source(y)
                if (bit(name(add(i, j))) != bit(plus(x, y)) or
                        bit(name(mul(i, j))) != bit(x+y)):
                    return False
            if comm and bit(x+y) != bit(y+x):
                return False
            if (x, y) in R and bit(plus(x, owe(y, x))) and not bit(y):
                return False
            for z in s:
                if (x, y) in R and ((bit(x+z) and not bit(y+z)) or
                                    (bit(z+x) and not bit(z+y))):
                    return False
                d, p = owe(x, y), plus(y, z)
                if d in s and p in s:
                    if (d, z) in R and bit(x) and not bit(p):
                        return False
                    if (x, p) in R and bit(d) and not bit(z):
                        return False
        for x, y, z in product(s, repeat=3):
            if (bit(plus(plus(x, y), z)) != bit(plus(x, plus(y, z))) or
                    bit(x+plus(y, z)) != bit(plus(x+y, x+z)) or
                    bit(plus(x, y)+z) != bit(plus(x+z, y+z))):
                return False
        return True

    def solve():
        try:
            return valid()
        except KeyError as missing:
            u = missing.args[0]
        for flag in (False, True):
            hit[u] = flag
            if solve():
                return True
        del hit[u]
        return False

    return solve()


def step(s, add, mul, comm, R, check=False):
    """Compute Phi(R) and save one separating sensor per omitted pair."""
    n = len(s)
    pairs = tuple(product(sorted(s, key=repr), repeat=2))
    gates = [(x, y, plus(x, y)) for x, y in pairs]
    base = sorted(s | {O} | {p for _, _, p in gates}, key=repr)
    bits = {u: 1 << i for i, u in enumerate(base)}
    reach = closure(graph(s, add, mul, comm, R), base)
    short = {x: sum(bits[y] for y in reach[x] if y in bits) for x in base}
    free = sorted(s-{O}, key=repr)
    forced, witness = set(pairs), {}
    tested = 0
    accepted = 0
    for c in range(2*(n+1)+1):
        for vals in product(range(c+1), repeat=len(free)):
            tested += 1
            w = dict(zip(free, vals))
            if O in s:
                w[O] = 0
            # Use the same physical label for coinciding prescribed columns.
            # A premature conflict must not be masked by overwriting a bit.
            pluses = [u for u in s if w[u] == c]
            hits = sum(bits[u] for u in pluses)
            misses = sum(bits[u] for u in s if w[u] != c)
            if c == 0:
                pluses.append(O)
                hits |= bits[O]
            else:
                misses |= bits[O]
            for x, y, p in gates:
                if w[x]+w[y] >= c:
                    pluses.append(p)
                    hits |= bits[p]
                else:
                    misses |= bits[p]
            implied = 0
            for u in pluses:
                implied |= short[u]
            ok = not (implied & misses) and all(w[x] <= w[y] for x, y in R)
            assert hits & ~implied == 0
            if check:
                assert ok == direct(s, add, mul, comm, R, c, w)
            if not ok:
                continue
            accepted += 1
            removed = {(x, y) for x, y in forced if w[x] == c and w[y] < c}
            if removed:
                extended = {v: c for u in pluses for v in reach[u]}
                extended.update(w)
                for i in removed:
                    witness[i] = (1, c, extended)
                forced -= removed
    assert accepted and R <= forced
    return forced, witness, (tested, accepted)


def trial(label, s, add, mul, comm, expected):
    """Terminal faithfulness, including one extra stability check."""
    pairs = set(product(s, repeat=2))
    R = set()
    history = []
    for k in range(len(pairs)+1):
        nxt, witness, counts = step(s, add, mul, comm, R, check=len(s) <= 2)
        history.append((len(nxt), counts[0], counts[1]))
        if R == nxt:
            break
        R = nxt
    else:
        raise AssertionError("Strict growth after the finite bound.")
    faithful = all(x == y or source(x) is None or source(y) is None
                   or (x, y) not in R or (y, x) not in R for x, y in pairs)
    assert set(witness) == pairs-R
    rows = list(witness.values())
    if R:
        rows.append((len(R), 0, {}))
    # The assembled ticket is independently checked against all original
    # conditions, rather than just the arcs used during elimination.
    assert accept(s, add, mul, rows, comm) == faithful == expected
    print(label, "n", len(s), "faithful", faithful, "rounds", k,
          "(forced, tested, legal projections)", history)


def main():
    a, m = diamond(True)
    trial("empty", set(), a, m, True, True)
    trial("one", {I}, a, m, True, True)
    trial("unit gate", {I, plus(I, I)}, a, m, True, True)
    trial("zero and unit", {O, I}, a, m, True, True)
    trial("two-element ring", {O, I}, lambda i, j: i ^ j,
          lambda i, j: i & j, True, False)
    # Cross-check all relations, including nonreflexive and asymmetric
    # intermediate states, on the sample where a gate is itself a column.
    tiny = {I, plus(I, I)}
    edges = list(product(sorted(tiny, key=repr), repeat=2))
    probes = 0
    for mask in range(1 << len(edges)):
        R = {p for i, p in enumerate(edges) if mask & (1 << i)}
        _, _, (tested, _) = step(tiny, a, m, True, R, check=True)
        probes += tested
    assert probes == 2240
    print("PASS: all 16 relations on a coincident gate,", probes, "direct probes.")
    roots = set(map(name, range(4)))
    trial("idempotent twin", roots, a, m, True, True)
    # This small sample does not yet exclude the negative twin. The
    # separate 47-word obstruction distinguishes the twins globally.
    trial("involutive, names only", roots, *diamond(False), True, True)
    u = name(2)
    trial("residual guard", {I, u, owe(I, u), plus(u, I)}, a, m, True, True)

    # Matrix units E12, E21 and both diagonal units in the binary relation
    # semiring. Swap codes 1 and 9 so name(1) names the identity relation.
    def swap(i):
        return 9 if i == 1 else 1 if i == 9 else i

    def union(i, j):
        return swap(swap(i) | swap(j))

    def compose(i, j):
        x, y = swap(i), swap(j)
        return swap(sum(1 << (2*r+t) for r, t in product(range(2), repeat=2)
                        if any((x & (1 << (2*r+k))) and (y & (1 << (2*k+t)))
                               for k in range(2))))

    s = set(map(name, (2, 4, 9, 8)))
    trial("matrix units", s, union, compose, False, True)
    trial("matrix units with exchange", s, union, compose, True, False)
    print("PASS: only fixed samples are decided.")


if __name__ == "__main__":
    main()
