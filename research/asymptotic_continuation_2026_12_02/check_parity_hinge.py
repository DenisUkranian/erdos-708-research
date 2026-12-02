from itertools import combinations
from random import Random

rng=Random(261231)

def subsets(seq):
    return [ss for k in range(len(seq)+1) for ss in combinations(seq,k)]

def replay(x,w,d):
    n=len(x)
    masks=subsets(range(n))
    unions={}
    def upper(f,r):
        key=(f,r)
        if key in unions:
            return unions[key]
        coef={}
        def descend(e):
            parity=len(e)%2
            if not parity and sum(x[i] for i in e)+x[e[0]]>r:
                return
            coef[sum(1<<i for i in e)] = 2*parity-1
            for t in f:
                if t<e[0]:
                    descend((t,*e))
        for t in f:
            descend((t,))
        unions[key]=coef
        return coef
    def f(t): return max(0,t-d)
    terms=[{},{}]
    def add(poly,m,c):
        poly[m]=poly.get(m,0)+c
    for q in range(n):
        def root(v): return f(v+w[q])-f(v)
        for p in range(2):
            add(terms[p],1<<q,root(0))
        for a in subsets(range(q)):
            if not a: continue
            r=100-x[q]-sum(x[i] for i in a)
            forb=tuple(i for i in range(a[-1]) if i not in a)
            if r<0 or any(x[i]>r for i in forb): continue
            coeff=root(sum(w[i] for i in a))-root(sum(w[i] for i in a[:-2]))
            if not coeff: continue
            b=(1<<q)+sum(1<<i for i in a)
            poly=terms[len(a)%2]
            add(poly,b,coeff)
            for m,c in upper(forb,r).items():
                assert sum(x[i] for i in range(n) if (m|b)>>i&1)<=100
                add(poly,m|b,-c*coeff)
    for a in masks:
        b=sum(1<<j for j in a)
        ww=sum(w[i] for i in a)
        for p,poly in enumerate(terms):
            g=sum(c for m,c in poly.items() if m&b==m)
            assert g<=f(ww),(x,w,d,a,p,g)
            if len(a)%2==p and sum(x[i] for i in a)<=100:
                assert g>=f(ww-100),(x,w,d,a,p,g)
    return 2*len(masks)

checks=0
for which in range(360):
    n = 4+which%6
    xs=sorted(rng.randint(2,64) for _ in range(n)) if which%2 else sorted(rng.randint(3,20) for _ in range(n))
    ws=[rng.randint(0,100) for _ in range(n)]
    checks+=replay(xs,ws,rng.randint(0,100))
print(checks,"exact source/target mask checks passed")
