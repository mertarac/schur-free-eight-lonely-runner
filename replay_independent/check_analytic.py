from pathlib import Path
import math,re
D=Path(__file__).resolve().parent
B=1797374
P=[]
for f in sorted((D/'analytic').glob('p*.log')):
 for l in f.read_text().splitlines():
  m=re.fullmatch(r'(\d+) CLEAR B=(\d+) modulus=(\d+) nodes=\d+ base_multisets=\d+ families=(\d+)/(\d+) packets8=(\d+)/(\d+) rows8=\d+ dyadic_nodes=\d+ leaf=(\d+) leaf_orbits=(\d+) actual=(\d+) maxfree=\d+ seconds=[.\d]+',l)
  if m:
   p,b,M,c1,c2,d1,d2,leaf,orbits,actual=map(int,m.groups());assert b==B and M>2*B and M%p==0 and M//p&(M//p-1)==0 and p>=127
   assert c1==c2 and c1>0 and d1==d2 and d1>0 and all(p%q for q in range(2,math.isqrt(p)+1))
   assert leaf==orbits==actual==0 # no terminal covering tuple, even before integer reconstruction
   P.append(p)
P=sorted(set(P));print('primes',len(P),P)
if len(P)>=17:
 s=P[:17];a=math.prod(s[:3]);assert a>B
 print('complete: required distinct primes =17 > 8*2=16 since least triple product',a,'exceeds',B)
else:print('not complete')
