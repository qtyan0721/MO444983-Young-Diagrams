from shift import *
from math import comb
import json

@cache
def terms(K):
 # shift.py, only the even-parity part is needed
 return [(v,F(c)) for w in range(1,K+1) for v in parts(w) if (len(v)+w)%2==0 and (c:=coef(K,v))]

def values(lam,L):
 return [F(0)]+[sum(F(2*a-2*i+1,2)**j-F(1-2*i,2)**j for i,a in enumerate(lam,1)) for j in range(1,L+1)]

def evalb(p,k):
 return sum(c*prod(p[i] for i in v) for v,c in terms(k))
def init(p,r):
 q=r+2;n=p[1]
 y=[F(0)]*len(p)
 y[:q]=p[:q]
 y[q]=p[r]*q*(24*n-r**3+56*r**2+140*r-1)/12-p[q]
 for j in range(q+1,2*r+2,2):y[j]=p[j]
 y[2*r+3]=p[2*r+3]+2*(2*r+3)*p[r]*(y[q]-p[q])
 return y

def roots(p,y,r,J,verify=False):
 # After solving the seed, two more forced moments per step
 for j in range(r+4,J+1,2):
  a=j+r+1
  def equation(k):
   f=g=R=F(0)
   for v,c in terms(k):
    if r>2 and any(i%2==0 and i<r for i in v):continue
    if max(v)>a or any(i>j and i%2==0 for i in v): raise AssertionError((j,k,v))
    R+=c*prod(p[i] for i in v)
    if a in v:g+=c*prod(y[i] for i in v if i!=a)
    elif j in v:
     assert v.count(j)==1
     f+=c*prod(y[i] for i in v if i!=j)
    else:R-=c*prod(y[i] for i in v)
   return f,g,R
  f,g,t=equation(a);u,v,s=equation(a+1)
  assert (f,g)==(-2*p[r],F(1,a)),(j,f,g)
  assert S.expand(u-v*f/g+F(r*(4*j+r+4),2)*p[r])==0,(j,u-v*f/g)
  y[j]=(s-v*t/g)/(u-v*f/g)
  y[a]=(t-f*y[j])/g
  if verify:
   for k in [a,a+1]:assert evalb(p,k)==evalb(y,k)
  yield j

# binomial basis for Frobenius positions shifted down by 1/2
def integer_moments(p,L):
 a=[F(1)]
 for j in range(1,L+1):
  a=[((a[i-1] if i else 0)-(j-F(1,2))*(a[i] if i<j else 0))/j for i in range(j+1)]
  yield sum(c*x for c,x in zip(a,p))
def screen2(w,J=14,r=2,verify=False):
 p=values(w,J+r+2)
 y=init(p,r)
 if verify:
  for k in range(2*r+2,2*r+5):assert evalb(y,k)==evalb(p,k)
 for j in roots(p,y,r,J,verify):
  for i,b in enumerate(integer_moments(y,j+1),1):
   if b.denominator!=1:return (j,i,b.denominator)
 return (0,0,0)
