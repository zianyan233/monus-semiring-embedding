#!/usr/bin/env python3
"""Exact reference checker for the bounded threshold criterion.

Words are tuples of letters.  Juxtaposition is Python tuple concatenation.
The test itself never asks for a target algebra.  Separate ambient examples
generate tickets, then pass only finite rows to the checker.
"""
from itertools import product
from functools import lru_cache


def name(a):
    return (("in", a),)


def plus(x, y):
    return (("plus", x, y),)


def owe(x, y):
    return (("shadow", x, y),)


def source(x):
    return x[0][1] if len(x) == 1 and x[0][0] == "in" else None


def grow(s, a, m):
    """One round of the Lean footprint, including its harmless extra names."""
    t = set(s) | {(), name(0), name(1)}
    for x, y in product(s, repeat=2):
        i, j = source(x) or 0, source(y) or 0
        t.update((plus(x, y), owe(x, y), x+y, name(a(i,j)), name(m(i,j))))
    return t


def references(s, add, mul):
    """Sparse part of grow(grow(s)) actually inspected in one trial."""
    t = set(s) | {(), name(0), name(1)}
    for x in s:
        t.update((name(0)+x, x+name(0)))
    for x, y in product(s, repeat=2):
        t.update((plus(x,y), x+y, plus(x,owe(y,x))))
        if source(x) is not None and source(y) is not None:
            i, j = source(x), source(y)
            t.update((name(add(i,j)), name(mul(i,j))))
        for z in s:
            t.update((plus(plus(x,y),z), plus(x,plus(y,z)),
                      x+plus(y,z), plus(x+y,x+z),
                      plus(x,y)+z, plus(x+z,y+z)))
    return t


def accept(s, add, mul, rows, commutative):
    """Check an exact ticket. Omitted columns are zero. Rows are run-length
    encoded as (multiplicity, cap, finite dictionary of weights)."""
    n = len(s)
    if sum(k for k, _, _ in rows) != n*n:
        return False
    if any(type(k) is not int or k <= 0 or type(c) is not int
           or not 0 <= c <= 2*(n+1) for k, c, _ in rows):
        return False
    if any(type(v) is not int or not 0 <= v <= c
           for _, c, w in rows for v in w.values()):
        return False
    if any(w.get(name(0), 0) for _, _, w in rows):
        return False
    memo = {}

    def hit(x):
        if x not in memo:
            memo[x] = sum(1 << i for i, (_, c, w) in enumerate(rows)
                          if w.get(x, 0) == c)
        return memo[x]

    def le(x, y):
        return (hit(x) & ~hit(y)) == 0

    def same(x, y):
        return hit(x) == hit(y)

    if not same(name(1), ()):
        return False
    for x in s:
        if not same(name(0)+x, name(0)) or not same(x+name(0), name(0)):
            return False
    for x, y in product(s, repeat=2):
        if commutative and not same(x+y, y+x):
            return False
        for _, c, w in rows:
            if le(x,y) and w.get(x,0) > w.get(y,0):
                return False
            if (w.get(plus(x,y),0) == c) != (w.get(x,0)+w.get(y,0) >= c):
                return False
        if le(x,y) and not le(plus(x,owe(y,x)),y):
            return False
        if source(x) is not None and source(y) is not None:
            i, j = source(x), source(y)
            if (not same(name(add(i,j)),plus(x,y))
                    or not same(name(mul(i,j)),x+y)
                    or (i != j and same(x,y))):
                return False
        for z in s:
            if not same(plus(plus(x,y),z),plus(x,plus(y,z))):
                return False
            if not same(x+plus(y,z),plus(x+y,x+z)):
                return False
            if not same(plus(x,y)+z,plus(x+z,y+z)):
                return False
            if le(x,y) and (not le(x+z,y+z) or not le(z+x,z+y)):
                return False
            if owe(x,y) in s and plus(y,z) in s:
                if le(owe(x,y),z) != le(x,plus(y,z)):
                    return False
    return True


def make_rows(s, a, m, value, sensors):
    """Generate a ticket from known examples using a sparse footprint."""
    cols = references(s,a,m)
    if len(s) <= 4:
        assert cols <= grow(grow(s,a,m),a,m)
    rows = [(1,c,{x: sensor(value(x)) for x in cols}) for c,sensor in sensors]
    copies = len(s)**2-len(rows)
    if copies:
        assert copies > 0
        rows.append((copies,0,{}))
    return rows


def diamond(twin):
    # z=0, e=1, a=2, top=3. Both algebras have the same entire addition.
    def add(i,j):
        return j if i==0 else i if j==0 else 3
    def mul(i,j):
        if i==0 or j==0: return 0
        if i==1: return j
        if j==1: return i
        if i==2 and j==2: return 2 if twin else 1
        return 3
    return add,mul


def twin_trials(extra=None):
    # Embedding in two copies of {0,1,2} with capped sum and product.
    # All four thresholds are necessary only as a convenient uniform supply.
    a,m = diamond(True)
    emb = ((0,0),(1,1),(1,2),(2,2))

    @lru_cache(maxsize=8192)
    def value(w):
        v=(1,1)
        for k in w:
            if k[0]=='in':
                u=emb[k[1]]
            else:
                x,y=value(k[1]),value(k[2])
                u=tuple(min(2,i+j) if k[0]=='plus' else max(0,i-j)
                        for i,j in zip(x,y))
            v=tuple(min(2,i*j) for i,j in zip(v,u))
        return v

    sensors=[(t,lambda v,k=k,t=t: min(t,v[k])) for k in (0,1) for t in (1,2)]
    z,e,u,b=map(name,range(4))
    roots={z,e,u,b}
    sample=roots | {(), owe(u,e), owe(e,u), plus(e,u), plus(u,e), plus(e,e),
                    plus(u,owe(e,u)), plus(e,owe(u,e)), u+u}
    trials=(roots,sample) if extra is None else (extra,)
    for s in trials:
        rows=make_rows(s,a,m,value,sensors)
        assert accept(s,a,m,rows,True)
        # Reusing the identical tickets for the involutive twin must fail.
        # This does not by itself rule out different tickets; obstruction.py does.
        assert not accept(s,*diamond(False),rows,True)
        bad=list(rows)
        k,c,w=bad[0]
        bad[0]=(k,c,{**w,z:1})
        assert not accept(s,a,m,bad,True)
    print("PASS: capped-product sample sizes", tuple(map(len,trials)), 
          "; altered product and bad rows rejected.")


def relation_trials():
    # The noncommutative semiring of binary relations on two points.
    # Unit is the diagonal mask 9. Exchange the codes 1 and 9 in source names.
    def swap(i):
        return 9 if i==1 else 1 if i==9 else i

    def compose(x,y):
        return sum(1 << (2*i+j) for i,j in product(range(2),repeat=2)
                   if any(x & (1 << (2*i+k)) and y & (1 << (2*k+j))
                          for k in range(2)))

    def a(i,j): return swap(swap(i)|swap(j))
    def m(i,j): return swap(compose(swap(i),swap(j)))

    def value(w):
        v=9
        for k in w:
            if k[0]=='in': u=swap(k[1])
            elif k[0]=='plus': u=value(k[1]) | value(k[2])
            else: u=value(k[1]) & ~value(k[2])
            v=compose(v,u)
        return v

    sensors=[(1,lambda x,k=k:(x>>k)&1) for k in range(4)]
    s=set(map(name,range(16))) | {owe(name(2),name(4)),plus(name(4),name(2))}
    rows=make_rows(s,a,m,value,sensors)
    assert accept(s,a,m,rows,False)
    assert not accept(s,a,m,rows,True)
    print("PASS: all 16 binary relations; general trial accepts, commutative trial rejects.")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    twin_trials()
    relation_trials()
