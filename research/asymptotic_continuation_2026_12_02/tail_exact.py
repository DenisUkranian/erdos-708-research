from itertools import product
from math import comb, prod
rows = tuple(product(range(7),range(6),range(2)))
trades = ((((6,0,0), 5), ((0,5,0), 3), ((0,1,1), 15), ((2,0,1), 15)))
def cost(row):
    return sum(a*b for a,b in zip(row,(17,21,82)))
def mom(v,row):
    return prod(comb(n,k) for n,k in zip(row,v))
def trade(v,row):
    if any(a>b for a,b in zip(row,v)):
        return 0
    return (-1)**(sum(v)-sum(row))*mom(row,v)
def delta(row):
    return sum(m*trade(v,row) for v,m in trades)
source = {row: -delta(row) for row in rows if delta(row)<0}
target = {row:delta(row) for row in rows if delta(row)>0}
assert all(cost(row)<=100 for row in source)
assert all(sum(m*mom(v,row) for row,m in source.items())==sum(m*mom(v,row) for row,m in target.items()) for v in rows if cost(v)<=100)
total = sum(source.values())
assert sum(target.values())==total
assert sum(m for row,m in source.items() if sum(row)>1) - sum(m for row,m in target.items() if sum(row)>0)==2
print('normalizer',total)
print('source',source)
print('target',target)
