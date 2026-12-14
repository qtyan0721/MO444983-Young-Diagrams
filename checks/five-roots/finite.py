from sympy import sqrt_mod
from itertools import product
def runs(p,pairs):
 # x=n*t, y=t^2
 hits=[]
 I=lambda a:pow(a,-1,p)
 for n,t in pairs:
  if not n*t%p:continue
  y=t*t%p
  a,b=(n+t)*I(2)%p,(n-t)*I(2)%p
  X=n*t%p
  Z=X*(n*n+y-8*n-165)*I(8)%p
  if not Z:continue
  K=(n**3-6*n*n+3*n*y-531*n-31482)*I(180)%p
  L=(2*K+8*n-639)%p
  W=(a**6-b**6+6*K*Z)%p
  w=(8*W*I(X)+8*K*n+2117*K-84*n*n-4252*n+891149)%p
  if not L and w:continue
  for h in (range(p) if not L else sqrt_mod(w*I(2*L),p,all_roots=True)):
   R=-2*X*L%p
   if (a+h)%p:A=(8*X*a-a**4-K*a*a+Z-R*I(a+h))%p
   else:A=(-8*X*b-b**4-K*b*b-Z-R*I(h-b))%p
   def f(i,s):
    return ((i+h)*(i**4+K*i*i-8*X*i+A+s*Z)+R)%p
   if f(-b,1) or f(a,-1):continue
   V=(a**5+b**5)%p
   v=v12(A,K,h,n,V,X)%p
   if v:continue
   def split(s):
    r=[1,h,K,h*K-8*X,A-8*X*h+s*Z,h*(A+s*Z)+R]
    for i in range(p):
     while len(r)>1:
      d=[1]
      for u in r[1:]:d.append((d[-1]*i+u)%p)
      if d[-1]:break
      r=d[:-1]
    return len(r)==1
   hits.append((p,n,t,h,split(1),split(-1)))
 print("prime and surviving ordered pairs before splitting",p,len(hits),flush=True)
 assert all(not (u and v) for *_,u,v in hits)

def v12(A,K,h,n,V,X):
 return (-29184*A+48*K**2*h**2-96*K**2*n-22140*K**2+384*K*h**2*n-4208*K*h**2-816*K*n**2-230288*K*n-9637460*K+384*V-1088*X**2+768*h**2*n**2-16832*h**2*n-3555396*h**2-3008*n**3-423192*n**2-48432296*n-162297131)
