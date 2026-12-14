from fractions import Fraction as Q
from math import prod
from functools import lru_cache
from itertools import combinations
import sys
N=20
one={0:Q(1)}
def add(*args):
 r={}
 for f in args:
  for k,v in f.items():r[k]=r.get(k,0)+v
 return {k:v for k,v in r.items() if v}
def scale(f,c):return {k:v*c for k,v in f.items()} if c else {}
def mul(f,g):
 r={}
 for i,a in f.items():
  for j,b in g.items():r[i+j]=r.get(i+j,0)+a*b
 return {k:v for k,v in r.items() if v}
def sym(k):return 1<<(5*(k-1))
def mon(m):return tuple(j for j in range(1,N+1) for i in range(m//sym(j)%32))
def show(f):return {'.'.join(map(str,mon(k))):str(v) for k,v in sorted(f.items())}
def Minit():
 P=[one]
 for k in range(1,N+1):P.append(add(*({i+sym(j):-v/k for i,v in P[k-j].items()} for j in range(1,k+1))))
 f=[Q(1)]+[0]*N
 M=[[]]
 for s in range(1,N+1):
  for j in range(1,N-s+1):f[j]-=Q(2*s-1,2)*f[j-1]
  M[0].append(scale(P[s],-1))
  for j in range(s+1,N+1):P[j]=add(P[j],scale(M[0][-1],f[j-s]))
 for a in range(1,N):
  r=M[-1]
  M.append([add(r[b+1],scale(r[b],-a-b),mul(r[0],M[0][b])) for b in range(N-a)])
 return M
M=Minit()
@lru_cache(None)
def det(a,b):
 if len(a)==1:return M[a[0]][b[0]]
 return add(*(scale(mul(M[a[-1]][x],det(a[:-1],b[:i]+b[i+1:])),(-1)**(len(a)-1-i)) for i,x in enumerate(b)))
def gen(k,n,lb=0):
 if n==0:
  if k==0:yield ()
  return
 for x in range(lb,(k-n*(n-1)//2)//n+1):
  for t in gen(k-x,n-1,x+1):yield (x,)+t
B=[one];L=[{}]
for k in range(1,N+1):
 B.append(add(*(scale(det(a,b),(-1)**sum(b)) for n in range(1,int(k**.5)+1) for j in range(k-n+1) for a in gen(j,n) for b in gen(k-n-j,n))))
 L.append(add(B[k],*(scale(mul(B[k-j],L[j]),Q(-j,k)) for j in range(1,k))))
 print('degree',k,'log terms',len(L[k]),flush=True)
with open("computed.txt","w") as f:
 for k,g in enumerate(L):
  for i,v in sorted(g.items()):print(k,v,*mon(i),file=f)
