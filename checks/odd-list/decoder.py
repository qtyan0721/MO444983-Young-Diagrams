"""First-digit list recovery at odd primes, using the minor-sum Pfaffian."""
from ctypes import CDLL,c_int,POINTER
from functools import lru_cache
from math import isqrt
evaluate=CDLL('./jet.so').evaluate
evaluate.restype=None
evaluate.argtypes=[c_int,c_int,POINTER(c_int),c_int,POINTER(c_int)]

def charge(p,M):
 return tuple(-sum(M[j]*pow(i-p//2,p-1-j,p) for j in range(1,p))%p for i in range(p))
def moments(p,c):
 return tuple(sum(v*pow(i-p//2,j,p) for i,v in enumerate(c))%p for j in range(p))
def area(p,c):
 assert sum(c)==0
 return sum(i*v+p*v*(v-1)//2 for i,v in enumerate(c))
def obs(p,c,tag,n):
 assert 1<=n<2*p
 r=(c_int*(n+1))()
 evaluate(p,tag,(c_int*p)(*[v%p for v in c]),n,r)
 return tuple(r)
def canonical(p,c):
 M=moments(p,c)
 r=next((j for j in range(2,p,2) if M[j]),None)
 if r and M[r]>p//2:return tuple(-v%p for v in c[::-1])
 return tuple(v%p for v in c)

def decode(p,tag,target,trace=False):
 assert 3<=p<=61 and all(p%d for d in range(2,isqrt(p)+1))
 tag%=p*p
 n=2*p-2
 assert len(target)>=n+1
 M=[0]*p;M[1]=tag%p
 def value(v,k):
  return obs(p,charge(p,v),tag,k)[k]
 # Before the first nonzero even moment, exposed squares occur at 2r.
 # Once it is known, each later even coordinate q enters at r+q+1.
 # An odd coordinate k < p enters linearly at k.
 states=[M];r=None
 for k in range(2,n+1):
  t=k if k%2==1 and k<p else None
  q=None
  if not r:
   if k%4==0:q=k//2
  elif k%2 and r<k-r-1<p:
   q=k-r-1
  if not t and not q:continue
  new=[]
  for m in states:
   for y in range((p//2+1 if not r else p) if q else 1):
    v=m.copy()
    if q:v[q]=y
    b=value(v,k)
    if t:v[t]=(k*(target[k]-b))%p
    elif b!=target[k]:continue
    if t and q and value(v,k+1)!=target[k+1]:continue
    new.append(v)
  if not new:return []
  if q and not r:
   assert len(new)==1
   if new[0][q]:r=q
  if trace and q:print('degree',k,'r',r,'q',q,'states',len(new))
  assert len(new)<=2*p
  if r and not (r%4==2 and 2*p>=5*r+20 and (2*p-r-4)%8==0):assert len(new)<=2
  states=new
 ans=[]
 for m in states:
  c=charge(p,m)
  if obs(p,c,tag,n)==tuple(target[:n+1]):ans.append(c)
 return ans
