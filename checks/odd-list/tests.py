from decoder import *
from random import Random
from math import factorial
# Unrelated oracle: actual Young diagram corner recursion
def parts(n,b):
 if n==0:yield ()
 for i in range(1,min(n,b)+1):
  for d in parts(n-i,i):yield (i,)+d
@lru_cache(None)
def census(d):
 if not d:return (1,)
 prev=[census(d[:j]+((a-1,) if a>1 else ())+d[j+1:]) for j,a in enumerate(d) if j+1==len(d) or a>d[j+1]]
 return (1,)+tuple(sum(u) for u in zip(*prev))
def check_diagrams():
 total=0
 for n in range(16):
  for d in parts(n,n):
   g=census(d)
   B=[factorial(n)*g[n-j]//(factorial(n-j)*g[n]) for j in range(n+1)]
   for p in [3,5,7,11,13,17,19]:
    c=[0]*p
    for j,i in enumerate(d,1):c[(i-j)%p]+=1;c[-j%p]-=1
    b=obs(p,c,area(p,c)%(p*p),2*p-2)
    assert b==tuple(t%p for t in (B+[0]*40)[:2*p-1])
    total+=1
 print('independent diagram comparisons',total)
def fullsmall(p):
 import itertools
 groups={}
 for v in itertools.product(range(p),repeat=p-1):
  c=(-sum(v),)+v
  if canonical(p,c)!=tuple(i%p for i in c):continue
  for t in range(p):
   tag=area(p,c)%p+p*t
   b=obs(p,c,tag,2*p-2)
   groups.setdefault((tag,b),[]).append(canonical(p,c))
 for (tag,b),v in groups.items():assert sorted(v)==sorted(decode(p,tag,b))
 print('exhaustive p, inputs',p,len(groups))
def check(p,c,tag=None,trace=False):
 if tag is None:tag=area(p,c)%(p*p)
 target=obs(p,c,tag,2*p-2)
 ans=decode(p,tag,target,trace)
 assert canonical(p,c) in ans
 return len(ans)
def randtest():
 rng=Random(444983)
 for p in [7,11,13,17,19,23,29,31]:
  counts=[]
  for r in range(2,p+2,2):
   u=[0]+[rng.randrange(p) if j%2 or j>=r else 0 for j in range(1,p)]
   if r<p:u[r]=rng.randrange(1,p)
   c=charge(p,u)
   counts.append(check(p,c,u[1]+p*rng.randrange(p)))
  print('p and sizes for each leading position and zero',p,counts)
if __name__=='__main__':
 check_diagrams()
 for p in [3,5]:fullsmall(p)
 assert check(11,(2,1,-9,-4,2,-2,9,1,1,2,-3))==2
 randtest()
