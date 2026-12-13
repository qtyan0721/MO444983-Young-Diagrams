from mirror import *
from pf import series
from reconstruct import decode
from branch import trans
from math import isqrt
from random import Random
# Cross-check eliminated slopes for symbolic input of fixed low weights at several r.
for r in [2,4,6]:
 for j in range(r+2,19-r,2):
  k=r+j+2
  p=[F(0)]+[F(i*i+3,i+4) for i in range(1,k+1)]
  for t in range(2,r,2):p[t]=0
  p[j]=p[k-1]=0
  base=series(p,k)
  def value(z):
   y=p.copy();y[j]=z
   y[k-1]=(k-1)*(base[k-1]-series(y,k)[k-1])
   assert y[k-1]==2*(k-1)*p[r]*z
   return series(y,k)[k]-base[k]
  plus,minus=value(1),value(-1)
  if j==r+2:assert plus+minus==F(1,j)
  else:assert plus==-minus==-r*(4*j+r+4)*p[r]/2
  print('checked r,j',r,j,flush=True)
rng=Random(444983)
for n in (30,50,96,120,200):
 cand=[(n,),(1,)*n]
 a=isqrt(n)
 cand.append((a+n-a*a,)+(a,)*(a-1))
 for _ in range(4):
  z=n;v=[]
  while z:
   x=rng.randint(1,min(z,2*a))
   v.append(x);z-=x
  cand.append(tuple(sorted(v,reverse=True)))
 for w in cand:
  assert decode(values(w,isqrt(2*n)),n,isqrt(n//2))==w,w
 print('decode n',n,flush=True)
