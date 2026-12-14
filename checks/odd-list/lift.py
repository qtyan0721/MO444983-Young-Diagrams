"""Exact recovery from prefix data, using an extra digit for provisional lifts.
The C++ harness is for indices <=122; the proof has no such restriction."""
from decoder import *

def inverse(p,Q):
 a=[[pow(i-p//2,j,Q) for i in range(p)]+[int(i==j) for i in range(p)] for j in range(p)]
 for j in range(p):
  k=next(k for k in range(j,p) if a[k][j]%p)
  a[k],a[j]=a[j],a[k]
  u=pow(a[j][j],-1,Q)
  a[j]=[(x*u)%Q for x in a[j]]
  for i in range(p):
   if i!=j:a[i]=[(x-a[i][j]*y)%Q for x,y in zip(a[i],a[j])]
 return [x[p:] for x in a]
def packed(p,c,n):
 assert n<=122 and sum(c)==0
 Q=p
 while Q<=n:Q*=p
 r=(c_int*(n+1))()
 evaluate(p,-1,(c_int*p)(*[v%Q for v in c]),n,r)
 return tuple(r)
def limit(p,M):
 B=(1+isqrt(1+8*M//p))//2
 A=p
 while A<=2*B:A*=p
 return A
def recover(p,M,target,trace=False):
 A=limit(p,M);K=2*A-2
 assert K<=122 and len(target)>K and all(x==0 for x in target[M+1:])
 first=decode(p,M%(p*p),target)
 inv=inverse(p,A*p)
 def rep(m):
  c=[sum(x*y for x,y in zip(row,m))%(A*p) for row in inv]
  c[0]-=sum(c)
  return c
 def read(m,k):return packed(p,rep(m),k)[k]
 out=[]
 for digits in first:
  m=list(moments(p,digits))
  r=next((j for j in range(2,p,2) if m[j]),None)
  odds=[];evens=[]
  u=p
  while u<=A:
   for j in range(1,p):
    if j%2:odds.append((j*u,j,u))
    else:evens.append(((j+1)*u-1,j,u))
   u*=p
  ok=True
  while True:
   H=odds[0][0] if odds else K+1
   s=evens[0][0] if evens else K+1
   L=s+r+1 if r else 2*s
   if min(H,L)>K:break
   assert H!=L
   k,j,u=(odds if H<L else evens).pop(0)
   pos=min(H,L)
   b=read(m,pos)
   m[j]+=u
   d=(read(m,pos)-b)%p
   m[j]-=u
   assert d
   a=(target[pos]-b)*pow(d,-1,p)%p
   if L<H and not r:
    a=next((x for x in range(p//2+1) if x*x%p==a),None)
    if a is None:ok=False;break
    if a:r=s
   m[j]+=u*a
   if trace:print('degree, coordinate, place, digit:',pos,j,u,a)
  if ok:
   c=tuple((t+A//2)%A-A//2 for t in rep(m))
   if sum(c)==0 and area(p,c)==M and packed(p,c,K)==tuple(target[:K+1]):out.append(c)
 return out
def test():
 from random import Random
 rng=Random(442)
 count=0
 for p in (3,5,7):
  for i in range(8):
   c=[rng.randint(-2,2) for _ in range(p-1)]
   c=tuple(c+[-sum(c)])
   M=area(p,c)
   K=2*limit(p,M)-2
   if K>122:continue
   target=packed(p,c,K)
   got=recover(p,M,target)
   assert c in got or tuple(-v for v in reversed(c)) in got,(p,M,c,got)
   count+=1
 for c in [(3,-6,3),(5,-5,0,0,0)]:
  p=len(c); M=area(p,c); K=2*limit(p,M)-2
  got=recover(p,M,packed(p,c,K))
  assert c in got or tuple(-v for v in reversed(c)) in got
  count+=1
 print('full integer lifts',count)
if __name__=='__main__':test()
