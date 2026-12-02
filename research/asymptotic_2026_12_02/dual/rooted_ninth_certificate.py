from fractions import Fraction as Q
from math import factorial
from itertools import product
D=10**6
def bound(r):
 t=(r-1)/(r+1)
 q=2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
 b=q+2*t**65/(65*(1-t*t))
 return q*D//1, -(-b*D//1)
def setup():
 B=400
 seq=[(bound(Q(B,2*i))[1],bound(Q(B-2*i,B-2*i-2))[0]) for i in range(50,100)]
 return bound(Q(2))[1],bound(Q(3))[1], bound(Q(7,3))[1],seq
l2,l3,l73,data=setup()
coefs=[(*K,24//(factorial(K[0])*factorial(K[1])*factorial(K[2])*factorial(K[3]))) for K in product(range(5),range(4),range(3),range(2)) if sum(K)==4 and sum(K[1:])<=3 and sum(K[2:])<=2]
def gn(s):
 a2=max(0,s-l2)**2 + 2*sum(max(0,s-x)*w for x,w in data)
 a3=max(0,s-l3)**3
 return 6*D**3+6*s*D**2+3*D*a2+a3
def fn(s):
 c=[0,min(s,l2),min(s,l73),min(s,l3),s]
 b=[c[i+1]-c[i] for i in range(4)]
 a4=sum(m*b[0]**i*b[1]**j*b[2]**k*b[3]**l for i,j,k,l,m in coefs)
 return 72*D**4+12*s*s*D**2-48*s*D**3-a4
print('Constants', l2,l3,l73,data)
print('Quadruples',coefs)
for step in [2000,1500,1250,1000,750,500,250]:
 vals=[(Q(gn(s)*fn(s+step),432*D**7),s/D) for s in range(960000,1386295,step)]
 ar,arg=min(vals)
 print(step,len(vals),float(ar),arg)
