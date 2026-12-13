"""Polynomial arithmetic evaluation of all B through k from arbitrary shifted powers.
The matrix has even size N. Work modulo z**(k+1)."""
from fractions import Fraction as F
from math import comb

def series(p,k):
 N=k+k%2
 if not k:return [1]
 # Newton identities for X_i = Y_i+N-1/2
 w=[N]+[p[j]+sum(F(1-2*i,2)**j for i in range(1,N+1)) for j in range(1,k+1)]
 if N>k:w.append(F(0))
 s=[sum(comb(j,i)*F(2*N-1,2)**(j-i)*w[i] for i in range(j+1)) for j in range(N+1)]
 e=[F(1)]
 for i in range(1,N+1):e.append(-sum(s[j]*e[i-j] for j in range(1,i+1))/i)
 # monic annihilator in falling factorial basis
 f=[1]
 for i in range(1,N+1):
  f=[e[i]]+[f[j-1]+(j*f[j] if j<len(f) else 0) for j in range(1,i+1)]
 h=[-v for v in f[:-1]]
 cols=[[int(i==j) for i in range(N)] for j in range(N)]+[h]
 for j in range(N,N+k-1):
  v=cols[-1]
  cols.append([(v[i-1] if i else 0)+(i-j)*v[i]+v[-1]*h[i] for i in range(N)])
 def make(i,j):
  o=[0]*(k+1)
  for a in range(i,i+k+1):
   if not cols[a][i]:continue
   for b in range(j,j+k-(a-i)+1):
    if b!=a and cols[b][j]:
     o[a+b-i-j]+=(1 if a<b else -1)*cols[a][i]*cols[b][j]
  return o
 def mul(a,b):
  o=[0]*(k+1)
  for i,x in enumerate(a):
   if x:
    for j in range(k-i+1):
     if b[j]:o[i+j]+=x*b[j]
  return o
 def div(a,b):
  assert b[0]==1
  c=[]
  for i in range(k+1):
   c.append(a[i]-sum(c[j]*b[i-j] for j in range(i) if c[j] and b[i-j]))
  return c
 mat={(i,j):make(i,j) for j in range(N) for i in range(j)}
 out=[1]+[0]*k
 for a in range(0,N,2):
  b=a+1;u=mat[a,b];out=mul(out,u)
  for i in range(b+1,N):
   x=div(mat[a,i],u);y=div(mat[b,i],u)
   for j in range(i+1,N):
    mat[i,j]=[v-r+s for v,r,s in zip(mat[i,j],mul(x,mat[b,j]),mul(y,mat[a,j]))]
 return out
def engine(p,k):return series(p,k)[k]
if __name__=='__main__':
 from reconstruct import *
 from demo import obs
 from random import Random
 rng=Random(444983)
 for k in range(2,15):
  p=[F(0)]+[F(rng.randrange(-50,50),rng.randrange(1,5)) for _ in range(k)]
  assert series(p,k)==[1,p[1]]+[evalb(p,i) for i in range(2,k+1)],k
 print('formal moments agree for k=2..14',flush=True)
 for w in [(7,4,3,1),(6,5,3,2),(5,4,2,2,1),(4,3,2,1)]:
  k=4*isqrt(sum(w))
  assert series(values(w,k),k)==[obs(w)(j) for j in range(k+1)]
  print(w,reconstruct(sum(w),obs(w),engine),flush=True)
