from fractions import Fraction as Q

U=Q(127,100)
KAP=Q(1,200)
F=Q(799,800)
A=Q(7,10)**2/2-Q(7,10)**3/6

def check(N):
    failures=[]
    count=0
    for j in range(N):
        a=Q(1,2)+Q(j,2*N); b=Q(1,2)+Q(j+1,2*N)
        e=Q(7,20)/a; d=e+Q(9,20); g=2*b/3
        lim=min(U,1+b/2)
        mid=[e,d,e+d,(F*U-b-b*b/2)/(F-b)] if b!=F else [e,d,e+d]
        edges=sorted({0,lim,*[v for v in mid if 0<v<lim]})
        def coeff(l,p,q):
            h=min(U-l,(b+b*b/2-b*l)/F)
            C=sorted([0,max(0,l-e),min(d,l),l])
            c,bb=C[p],C[q]
            ell=lambda c:min(l,c+e)
            K=lambda c:c*(g*ell(c)+(1-g)*c/2-1+KAP)-A*max(c-d,0)
            x=K(bb)+bb*h/2
            y=K(c)-K(bb)
            z=(ell(c)-1+c-bb+KAP)*h
            return [x,x+y/3,x+2*y/3+z/6,x+y+z/2+h*h/3]
        for l,r in zip(edges,edges[1:]):
            for p in range(4):
                for q in range(p+1):
                    lo=coeff(l,p,q); mi=coeff((l+r)/2,p,q); hi=coeff(r,p,q)
                    for k in range(4):
                        count+=3
                        violation=max(lo[k],2*mi[k]-(lo[k]+hi[k])/2,hi[k])
                        if violation>0: failures.append((violation,j,l,r,p,q,k))
    return count,sorted(failures,reverse=True)
if __name__ == "__main__":
    count, failures = check(8)
    assert not failures, failures[:3]
    print(f"All {count} distinct-cell Bernstein signs passed.")
