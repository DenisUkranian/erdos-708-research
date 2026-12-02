from fractions import Fraction as Q
D=10**6
K=48

def bound(r):
    t=(r-1)/(r+1)
    a=2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
    b=a+2*t**65/(65*(1-t*t))
    return a*D//1, -(-b*D//1)

l2=bound(Q(2))[1]
l3=bound(Q(3))[1]
max_s=bound(Q(9,2))[1]
pairs=[(bound(Q(200,i))[1],bound(Q(200-i,199-i))[0]) for i in range(45,100)]
quartic_logs=[bound(Q(9*i,K))[1] for i in range(K//9+1,K//2)]
indexes=list(range(K//9,K//2))

def gn(s):
    a2=max(0,s-l2)**2+2*sum(max(0,s-x)*w for x,w in pairs)
    return 6*D**3+6*s*D**2+3*D*a2+max(0,s-l3)**3

def fn(s):
    c=[0,*[min(s,x) for x in quartic_logs],s]
    b=[v-u for u,v in zip(c,c[1:])]
    pq=[0]*(K+1)
    for i,x in zip(indexes,b):
        for j,y in zip(indexes,b):
            pq[i+j]+=x*y
    ps=[0]
    for x in pq:
        ps.append(ps[-1]+x)
    a4=sum(pq[t]*ps[K-t+1] for t in range(K+1))
    return 72*D**4+12*s*s*D**2-48*s*D**3-a4

if __name__ == "__main__":
    step = 2000
    cells = list(range(960000, max_s, step))
    assert len(cells) == 273
    assert cells[-1] + step == 1506000
    minimum, location = min(
        (Q(gn(s) * fn(s + step), 432 * D**7), s)
        for s in cells
    )
    assert minimum > Q(1001, 1000)
    print(f"{len(cells)} cells, each strictly above 1001/1000")
    print(f"Minimum exact product: {minimum} at s={location}/{D}")
