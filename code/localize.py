"""Outer-site Christoffel test and inner-site Fejer rounding over Q."""
from fractions import Fraction as F
from math import isqrt
import sympy as S
from mirror import values

def orders(n,R):
 b=(2*n)//R
 s=(2*n-1).bit_length()
 D=b+(b+1)*s
 k=isqrt(5*R-1)+1
 return D,k,max(2*D+1,2*(k-1))

def far(p,n,R,D):
 # PSD Hankel matrix. If singular the support is exactly the zero set
 # of its minimal annihilator. Otherwise use the inverse quadratic form.
 H=S.Matrix(D+1,D+1,lambda i,j:p[int(i+j)+1])
 X=[F(2*i+1,2) for i in range(-n,n) if abs(2*i+1)>2*R]
 null=H.nullspace()
 if null:
  return {x for x in X if all(sum(v*x**j for j,v in enumerate(q))==0 for q in null)}
 I=H.inv()
 def keep(x):
  v=S.Matrix([x**i for i in range(D+1)])
  return (v.T*I*v)[0]<=2
 return {x for x in X if keep(x)}

def kernel(k,R):
 # in u=x-t. Expand ((1-T_k(1-u/R))/(k^2*u/R))^2.
 z=S.symbols('z')
 g=S.Poly(1-S.chebyshevt(k,1-z/R),z)
 f=sum(F(g.nth(i)*R,k*k)*z**(i-1) for i in range(1,k+1))
 return S.Poly(f**2,z)
def near(p,R,k):
 g=kernel(k,R);d=2*(k-1)
 z=g.gens[0]
 rem=list(p[:d+1]);X=set()
 for i in range(R-1,-R-1,-1):
  x=F(2*i+1,2)
  h=S.Poly(g.as_expr().subs(z,x-z),z)
  y=sum(F(h.nth(j))*q for j,q in enumerate(rem))
  v=round(y)
  if v:
   if v!=(1 if x>0 else -1) or abs(y-v)>=F(1,2):raise ValueError('invalid candidate')
   X.add(x)
   for j in range(d+1):rem[j]-=v*x**j
 if any(rem):raise ValueError('nonzero remainder')
 return X

def locate(p,n,R,D,k):
 X=far(p,n,R,D)
 p=[v-sum((1 if x>0 else -1)*x**j for x in X) for j,v in enumerate(p)]
 return X|near(p,R,k)

def pts(w):
 return {F(2*a-2*i+1,2) for i,a in enumerate(w,1) if a>=i}|{F(2*i-2*sum(a>=i for a in w)-1,2) for i,a in enumerate(w,1) if a>=i}
if __name__=='__main__':
 for w,R in [((6,4,2),6),((9,4,3,1),6),((12,7,3,3,1),9),((5,)*5,5)]:
  n=sum(w);D,k,J=orders(n,R)
  p=values(w,J)
  assert locate(p,n,R,D,k)==pts(w)
  print(w,R,D,k,J,'OK',flush=True)
 # Exercise invertible matrix branch, with smaller trial degree than guarantee
 w=(28,10,9,8,7,6,5,4,3,2,1)
 n=sum(w);R=13;D=7;k=9
 p=values(w,max(2*D+1,2*(k-1)))
 assert len(pts(w))>D
 assert locate(p,n,R,D,k)==pts(w)
 print('invertible test OK',flush=True)
 for h in [4,6,8,10,12,18]:
  n=10**h
  R=int((n*(2*n-1).bit_length())**(2/3))
  D,k,J=orders(n,R)
  print(n,R,'square',4*isqrt(n//2),'local',2*J)
