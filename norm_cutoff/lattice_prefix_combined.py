from fractions import Fraction as F
from itertools import combinations
from math import prod,isqrt
import sys
n=7
gs=[F(3,23),F(5,33),F(2,11),F(3,13),F(2,7),F(2,5),F(1,2)]
if len(sys.argv)>1:gs[0]=F(sys.argv[1])
cs=[([F(i<j) for i in range(n)],4*(g-F(1,8))**2) for j,g in enumerate(gs,1)]
for i in range(n-1):
 a=[F(0)]*n;a[i]=F(-3,4);a[i+1]=F(1);cs.append((a,F(0)))
def solve(indices):
 a=[cs[i][0][:]+[cs[i][1]] for i in indices]
 for j in range(n):
  k=next((k for k in range(j,n) if a[k][j]),None)
  if k is None:return None
  a[j],a[k]=a[k],a[j]
  z=a[j][j];a[j]=[t/z for t in a[j]]
  for k in range(n):
   if k!=j and a[k][j]:
    z=a[k][j];a[k]=[a[k][i]-z*a[j][i] for i in range(n+1)]
 return tuple(a[i][-1] for i in range(n))
points=set()
for indices in combinations(range(len(cs)),n):
 v=solve(indices)
 if v is not None and all(sum((a*x for a,x in zip(row,v)),F(0))>=b for row,b in cs):
  points.add(v)
p=min(points,key=prod)
bound=1/prod(p)
floor=isqrt(bound.numerator//bound.denominator)
assert floor**2<=bound<(floor+1)**2
print('gs',gs)
print('vertices',len(points))
print('minimizer',p,'product',prod(p))
print('squared norm bound',bound,'floor(norm bound)',floor)
