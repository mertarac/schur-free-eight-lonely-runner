"""Independent rational check: fraction-free Bareiss solve and a residual recheck."""
from itertools import combinations
from fractions import Fraction as Q
from math import prod, isqrt
g=tuple(map(Q,("3/23","5/33","2/11","3/13","2/7","2/5","1/2")))
b=[4*(x-Q(1,8))**2 for x in g]
A=[[int(j<=i)*s.denominator for j in range(7)]+[s.numerator] for i,s in enumerate(b)]
A.extend([[-3*int(j==i)+4*int(j==i+1) for j in range(7)]+[0] for i in range(6)])
def bareiss(R):
 a=[r[:] for r in R];last=1
 for j in range(7):
  piv=next((k for k in range(j,7) if a[k][j]),None)
  if piv is None:return
  a[j],a[piv]=a[piv],a[j]
  for h in range(j+1,7):
   for k in range(j+1,8):
    e=a[h][k]*a[j][j]-a[h][j]*a[j][k]
    q,r=divmod(e,last);assert not r
    a[h][k]=q
   a[h][j]=0
  last=a[j][j]
 z=[]
 for i in reversed(range(7)):
  z.insert(0,(Q(a[i][7])-sum(x*y for x,y in zip(a[i][i+1:7],z)))/a[i][i])
 assert all(sum(x*y for x,y in zip(row,z))==row[-1] for row in R)
 return tuple(z)
P=set();counts=[0,0]
for I in combinations(A,7):
 counts[0]+=1;z=bareiss(I)
 if z is None:continue
 counts[1]+=1
 if all(sum(x*y for x,y in zip(z,row))>=row[-1] for row in A):P.add(z)
v=min(P,key=prod);B=1/prod(v)
print("systems",counts,"vertices",len(P),"minimizer",v,"squared bound",B,"strict norm cutoff",1+isqrt(B.numerator//B.denominator))
assert B==Q(1060069792636974212093,328138875)
