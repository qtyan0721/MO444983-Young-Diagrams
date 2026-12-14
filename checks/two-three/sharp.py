"""Jacobian check via dual numbers for prime-field specializations.
The starting point solves coefficient equations. The quadratics and
cubics only have to split after passing to a number field."""
import cert
from math import prod
from sympy import Matrix
class Jet:
 def __init__(self,x,y=0):
  self.x=x%p;self.y=y%p
 def __add__(self,b):
  if not isinstance(b,Jet):b=Jet(b)
  return Jet(self.x+b.x,self.y+b.y)
 __radd__=__add__
 def __neg__(self):return Jet(-self.x,-self.y)
 def __sub__(self,b):return self+-b
 def __rsub__(self,b):return b+-self
 def __mul__(self,b):
  if not isinstance(b,Jet):b=Jet(b)
  return Jet(self.x*b.x,self.y*b.x+self.x*b.y)
 __rmul__=__mul__
 def __pow__(self,r):
  if r==0:return Jet(1)
  return Jet(pow(self.x,r,p),r*pow(self.x,r-1,p)*self.y)
def sums(a):
 # coefficients in descending order, except leading one
 l=[Jet(0)]
 for i in range(1,14):
  l.append(-sum(c*(j if j==i else l[i-j]) for j,c in enumerate(a,1) if j<=i))
 return l
def diff(a,b):return [u-v for u,v in zip(sums(a),sums(b))]
def B(w,k):
 return sum(int(c.p)*pow(int(c.q),-1,p)*prod(w[i] for i in v) for v,c in cert.C.terms(k))
p=29
point=[5,26,18,2,20,27,9,4,24,21]
def sharp():
 cols=[]
 for j in range(10):
  a=[Jet(v,int(i==j)) for i,v in enumerate(point)]
  c=diff(a[:2],a[2:4]);d=diff(a[4:7],a[7:])
  gaps=[B(d,k)-B(c,k) for k in range(1,14)]
  eq=[d[k]-c[k] for k in (1,2,3,5)]+gaps[6:12]
  assert all(not f.x for f in eq+gaps[:12])
  cols.append([f.y for f in eq])
 det=int(Matrix(cols).det())%p
 print('p, determinant, M1, M2, delta M4, delta B13',p,det,c[1].x,c[2].x,(d[4]-c[4]).x,gaps[12].x)
 assert det*c[2].x*(d[4]-c[4]).x*gaps[12].x%p
if __name__=='__main__':sharp()
