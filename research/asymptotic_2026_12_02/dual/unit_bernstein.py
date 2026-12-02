from fractions import Fraction as Q
U=Q(127,100); e=Q(7,20); d=Q(4,5); a=Q(7,10)**2/2-Q(7,10)**3/6
edges=[0,e,d,d+e,U]
def corners(lam,j):
    l0=lam if j==0 else e
    c1=0 if j==0 else lam-e
    c2=lam if j<2 else d
    knots=[(Q(0),l0,Q(0)),(c1,lam,a*(c1-d) if j==3 else Q(0)),
           (c2,lam if j<3 else d+e,Q(0)),(lam,lam,a*(lam-d) if j>=2 else Q(0))]
    if j==3: knots[1],knots[2]=knots[2],knots[1]
    return knots
def bern(lam,j,p,q):
    h=U-lam
    cs=corners(lam,j)
    c,lc,rc=cs[p]; b,lb,rb=cs[q]
    Kc=c*(2*lc/3+c/6-1+G)-rc
    Kb=b*(2*lb/3+b/6-1+G)-rb
    C=Kb+b*h/2; E=Kc-Kb; F=(lc-1+c-b+G)*h
    return [C, C+E/3, C+2*E/3+F/6, C+E+F/2+h*h/3]
def check(steps):
    bad=[]
    for j,(L,R) in enumerate(zip(edges,edges[1:])):
        for i in range(steps):
            lo=L+(R-L)*i/steps; hi=L+(R-L)*(i+1)/steps; mi=(lo+hi)/2
            for p in range(4):
                for q in range(p+1):
                    x=bern(lo,j,p,q); y=bern(mi,j,p,q); z=bern(hi,j,p,q)
                    for k in range(4):
                        coeff=[x[k],2*y[k]-(x[k]+z[k])/2,z[k]]
                        if max(coeff)>0: bad.append((j,i,p,q,k,max(coeff),float(max(coeff))))
    return bad
G=Q(1,100)
assert not check(1)
print("All 480 rational Bernstein signs passed.")
