#!/usr/bin/env python3
"""A finite obstruction, verified by exact closure under necessary rules.

Unlike testing guessed ambient models, this rejects every possible ticket
at one fixed sample.  Each relation edge says the row-hit support at its
first word is included in the support at the second.  No interpretation
of a shadow letter as a particular difference is supplied to the checker.
"""
from itertools import product
from matrix import name, plus, owe, diamond, twin_trials


def sample():
    z,e,a,t=map(name,range(4))
    r=owe(e,a)
    v=owe(e,r)
    d=plus(r,r)
    b=owe(a,d)
    ee=plus(e,e)
    aa=plus(a,a)
    eee=plus(ee,e)
    s={z,e,a,t,(),r,v,d,b,ee,aa,eee,a+a,a+e,
       plus(a,r),plus(r,a),plus(e,r),plus(r,e),plus(t,e),
       plus(r,v),plus(v,r),plus(a,v),plus(v,v),
       a+plus(r,v),plus(a+r,a+v),plus(d,b),plus(a,r),
       plus(plus(d,b),r),plus(d,plus(b,r)),plus(b,r),
       plus(r,b),plus(d,plus(r,b)),plus(plus(d,r),b),
       plus(d,r),eee+r,plus(ee+r,e+r)}
    for u in (r,v):
        s.update((a+u,e+u,ee+u,aa+u,plus(a+u,a+u),plus(e+u,e+u)))
    return s


def universal_local_laws(n):
    # All scalar possibilities in the allowed height range, including cap 0.
    # Monotonicity of integer addition extends the test to arbitrary ordered
    # replacements one coordinate at a time.
    tested=0
    for c in range(2*(n+1)+1):
        for x,y in product(range(c+1),repeat=2):
            tested+=1
            assert (c <= x+0)==(x==c)
            assert x!=c or x+y>=c
            assert (x+y>=c)==(y+x>=c)
            if x<c and x+y>=c:
                assert x+1+y>=c
            # Universal midpoint law. Both doubles must hit when their
            # common lower bound hits. Hence the mixed pair hits.
            if x+x>=c and y+y>=c:
                assert x+y>=c
    return tested


def close(s,a,m,midpoint=True):
    # Work entirely in the finite graph on s; ignore every condition
    # referencing an absent column. Ignoring constraints is safe for refutation.
    idx={x:i for i,x in enumerate(sorted(s,key=repr))}
    edges=set()
    unary=[]
    binary=[]

    def put(x,y,both=False):
        if x in s and y in s:
            edges.add((idx[x],idx[y]))
            if both: edges.add((idx[y],idx[x]))

    def rule(a,b,x,y):
        if a in s and b in s and x in s and y in s:
            unary.append(((idx[a],idx[b]),(idx[x],idx[y])))

    def simultaneous(a,b,c,d,x,y):
        if all(w in s for w in (a,b,c,d,x,y)):
            binary.append(((idx[a],idx[b]),(idx[c],idx[d]),(idx[x],idx[y])))

    names=[(i,name(i)) for i in range(4) if name(i) in s]
    put(name(1),(),True)
    for (i,x),(j,y) in product(names,repeat=2):
        put(name(a(i,j)),plus(x,y),True)
        put(name(m(i,j)),x+y,True)

    pairs=[(x,y) for x,y in product(s,repeat=2) if plus(x,y) in s]
    for x in s:
        put(x,x)
    for x,y in product(s,repeat=2):
        rule(x,y,plus(x,owe(y,x)),y)
    for x,y in pairs:
        put(x,plus(x,y))
        put(y,plus(x,y))
        put(plus(x,y),plus(y,x),True)
        for z in s:
            # Residual test: d ≤ z iff lhs ≤ rhs + z.
            # Here rhs=x and z=y; the argument z below is lhs.
            d=owe(z,x)
            rule(d,y,z,plus(x,y))
            rule(z,plus(x,y),d,y)
            put(plus(plus(x,y),z),plus(x,plus(y,z)),True)
            put(z+plus(x,y),plus(z+x,z+y),True)
            put(plus(x,y)+z,plus(x+z,y+z),True)
            if midpoint:
                simultaneous(z,plus(x,x),z,plus(y,y),z,plus(x,y))
    for (x,y),(u,v) in product(pairs,repeat=2):
        simultaneous(x,u,y,v,plus(x,y),plus(u,v))

    for z in s:
        left=[x for x in s if z+x in s]
        right=[x for x in s if x+z in s]
        for x,y in product(left,repeat=2): rule(x,y,z+x,z+y)
        for x,y in product(right,repeat=2): rule(x,y,x+z,y+z)

    rounds=0
    while True:
        rounds+=1
        before=len(edges)
        edges.update(out for src,out in unary if src in edges)
        edges.update(out for u,v,out in binary if u in edges and v in edges)
        dest=[set() for _ in s]
        for i,j in edges: dest[i].add(j)
        for i in range(len(dest)):
            for j in dest[i]:
                edges.update((i,k) for k in dest[j])
        if before==len(edges): break
    collapsed=[(i,j) for (i,x),(j,y) in product(names,repeat=2)
               if i<j and (idx[x],idx[y]) in edges and (idx[y],idx[x]) in edges]
    return collapsed,rounds,len(edges)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Assertions must be enabled.')
    s=sample()
    print("Words:",len(s),"Scalar checks:",universal_local_laws(len(s)))
    bad=close(s,*diamond(False))
    control=close(s,*diamond(True))
    print("Involutive: forced identifications, rounds, inequalities:",bad)
    print("Idempotent twin (control):",control)
    assert (1,2) in bad[0]
    assert not control[0]
    twin_trials(s)
    print("PASS: every ticket for the involutive source on this sample violates distinctness.")
