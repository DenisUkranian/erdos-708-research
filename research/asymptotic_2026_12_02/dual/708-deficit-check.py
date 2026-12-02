import random
from itertools import combinations
rng=random.Random(708)
N=8
solved=0
for ii in range(1200):
 x=sorted(rng.choices(range(3,25),k=N))
 e=rng.choices(range(11),k=N)
 masks=range(1<<N)
 C=[sum(x[j] for j in range(N) if m>>j&1) for m in masks]
 E=[sum(e[j] for j in range(N) if m>>j&1) for m in masks]
 if any(C[m]<=30 and (E[m]+max(e)>40 or (m.bit_count()==3 and 2*E[m]+max(e)>60)) for m in masks): continue
 coef={}
 def rec(m):
  i=(m&-m).bit_length()-1
  odd=m.bit_count()%2
  if not odd and C[m]+x[i]>30:
   if C[m]<=30: coef[m]=max(0,E[m]-20)
   else: assert E[m]<=20
  elif odd and any(C[m]+x[j]>30 and E[m]+e[j]>20 for j in range(i)):
   coef[m]=max(e[:i])
  else:
   assert C[m]<=30
   coef[m]=(1 if odd else -1)*(20-E[m])
   for j in range(i): rec(m|1<<j)
 for i in range(N):rec(1<<i)
 for m in masks:
  v=sum(a for k,a in coef.items() if not k&~m)
  w=20*m.bit_count()-E[m]
  assert min(w,20)<=v and (C[m]>30 or v<=min(w,40)), (x,e,m,v)
 solved+=1
print(solved)
