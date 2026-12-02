from itertools import combinations
from math import comb
import random
rng=random.Random(20261202)
def bits(m):
    return [1<<i for i in range(m.bit_length()) if m>>i&1]
def verify(F,n):
    beta={}
    for E in range(1<<n):
        cc={d:d for d in F if d&~E==0}
        def root(v):
            while v!=cc[v]:
                v=cc[v]
            return v
        for a,b in combinations(cc,2):
            if (a|b)!=E:
                cc[root(b)]=root(a)
        beta[E]=max(0,len({root(v) for v in cc})-1)
    refiners={}
    for i,d in enumerate(F):
        diff={old&~d for old in F[:i]}
        G=[z for z in diff if not any(w!=z and w&~z==0 for w in diff)]
        S=sum(w for w in G if w.bit_count()==1)
        refiners[d]=(S, ((1<<n)-1)&~(S|d))
    for C in range(1<<n):
        active=[d for d in F if not d&~C]
        h=len(active)-sum(w for E,w in beta.items() if not E&~C)
        j=0
        for d in active:
            S,T=refiners[d]
            k=(T&C).bit_count()
            q=0 if not k else 1 if k==1 else 1+(k-2)*(1<<(k-2))
            j+=-1+(S&C).bit_count()+q
        assert h<=bool(active)
        assert j>=any(d!=C for d in active)-h
ct=0
for family in range(1<<15):
    F=[d for d in range(1,16) if family>>(d-1)&1]
    if any((a&b) in (a,b) for a,b in combinations(F,2)): continue
    rng.shuffle(F)
    verify(F,4)
    ct+=1
for n in [6,7,8]:
    for _ in range(80):
        masks=list(range(1,1<<n))
        rng.shuffle(masks)
        F=[]
        for d in masks:
            if rng.random()<0.25 and not any((d&f) in (d,f) for f in F):
                F.append(d)
        verify(F,n)
print(ct, 'antichains n=4; 240 random antichains n=6,7,8 passed')
