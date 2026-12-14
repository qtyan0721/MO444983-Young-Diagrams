"""Independent exact check of the rational log formulas on a unisolvent set."""
from fractions import Fraction as Q
from math import prod,factorial
from coefficient import L
def partitions(n,m):
 if n==0:yield ()
 for a in range(1,min(n,m)+1):
  for d in partitions(n-a,a):yield (a,)+d
G={():[1]}
def chains(d):
 return [1]+[sum(x) for x in zip(*(G[d[:i]+((a-1,) if a>1 else ())+d[i+1:]] for i,a in enumerate(d) if i+1==len(d) or a>d[i+1]))]
N=20
polys=[[(m,v) for m,v in f.items()] for f in L[:N+1]]
for k,terms in enumerate(polys):
 for t,v in terms:
  assert sum(t)<=k and sum(i%2==0 for i in t)%2==0
  assert v.denominator%11 or (k==11 and t==(11,) and v==Q(1,11))
  if k>=7:
   for j in [7,9,10,8]:
    # inspect differences in the delayed variables
    if j not in t:continue
    if (j,k) in [(7,i) for i in range(7,14)]+[(9,i) for i in range(9,17)]+[(10,13),(10,14)]:
     assert t.count(j)==1 and set(t)<={1,2,3,5,j},(k,j,t)
D=2**N*factorial(N)
P=[[(t,int(v*D)//(2**sum(t))) for t,v in terms] for terms in polys]
for k,f in enumerate(P):
 for (t,u),(_,v) in zip(f,polys[k]):assert u*2**sum(t)==v*D
for n in range(N+1):
 for d in partitions(n,n):
  if n:G[d]=chains(d)
  p=[sum((2*v-2*i-1)**j-(-2*i-1)**j for i,v in enumerate(d)) for j in range(N+1)]
  log=[sum(c*prod(p[j] for j in t) for t,c in f) for f in P]
  b=[factorial(n)*G[d][n-k]//(factorial(n-k)*G[d][-1]) if k<=n else 0 for k in range(N+1)]
  for k in range(1,N+1):
   assert D*k*b[k]==sum(i*log[i]*b[k-i] for i in range(1,k+1)),(d,k)
print('Exact interpolation passed:',len(G),'partitions through 20, including zero padding.')
