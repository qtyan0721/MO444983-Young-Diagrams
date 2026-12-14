"""Reproduce the short-prefix calculation. Python 3.11+, SymPy. Keep assertions enabled."""
import json
from math import factorial,prod,gcd
from functools import cache
from itertools import combinations_with_replacement
import sympy as S
from sympy import Rational as Q
data=json.load(open("terms.json"))
def terms(k):
 return [(v,Q(a,b)) for v,a,b in data[str(k)]]
def obs(P,k):
 return sum(c*prod(P[i] for i in v) for v,c in terms(k))
@cache
def dim(w):
 if not w:return 1
 return sum(dim(w[:i]+((a-1,) if a>1 else ())+w[i+1:]) for i,a in enumerate(w) if i+1==len(w) or w[i+1]<a)
def parts(n,b):
 if n==0:yield ()
 for a in range(1,min(n,b)+1):
  for r in parts(n-a,a):yield (a,)+r
def certify():
 for k in range(1,12):
  assert all(1<=sum(v)<=k and min(v)>0 and (2**k*factorial(k))%int(c.q)==0 for v,c in terms(k))
  count=0
  for n in range(k+1):
   for w in parts(n,n):
    P=[0]+[sum((a-i-Q(1,2))**s-(-i-Q(1,2))**s for i,a in enumerate(w)) for s in range(1,k+1)]
    assert obs(P,k)*dim(w)==(factorial(k) if n==k else 0)
    count+=1
  print("degree, interpolation points",k,count)
n,X,U,Y,V,W,K,J,Z,e,a,b,t=S.symbols("n X U Y V W K J Z e a b t")
def prefix():
 # Verify the initial triangular differences and extract successive constraints.
 p=S.symbols("p0:12")
 for k,i,c in [(1,1,1),(3,3,Q(1,3)),(4,2,Q(1,4)),(5,5,Q(1,5))]:
  r=S.expand(obs(p,k)-c*p[i]**(2 if k==4 else 1))
  assert r.free_symbols.issubset(set({1:[],3:[p[1]],4:[p[1],p[3]],5:[p[1],p[2],p[3]]}[k]))
  if k==5: assert S.expand(r-r.subs(p[2],-p[2]))==0
 l=[0,n,X,U,Y+4*Z,V]+list(p[6:])
 r=[0,n,X,U,Y-4*Z,V]+list(S.symbols('r6:12'))
 def diff(k):return S.expand(obs(r,k)-obs(l,k))
 assert diff(6)==0
 assert S.expand(diff(7)-(r[7]-l[7])/7-16*X*Z)==0
 r[7]=l[7]-112*X*Z
 print("degree 8 difference",S.factor(diff(8)))
 assert S.expand(diff(8)+Z*(2*Y-(8*n+165)*X))==0
 def sums(v):
  s=[4]
  for i in range(1,12):
   s.append(S.expand(-sum((s[i-j] if j<i else j)*d for j,d in [(2,K),(3,e),(4,v)] if j<=i)))
  return s
 D=[S.expand((j-i)*Q(1,2)) for i,j in zip(sums(J-Z),sums(J+Z))]
 assert D[4]==-4*Z and D[7]==7*e*Z
 M=[0,n,X,U,(8*n+165)*X/2,V,W]+list(p[7:])
 l=[i-j for i,j in zip(M,D)]
 r=[i+j for i,j in zip(M,D)]
 subs={e:-8*X}
 for k in range(7,12):
  g=S.factor(diff(k).subs(subs)/Z)
  print('difference divided by Z after earlier equations',k,g)
  if k<=8:assert g==0
  elif k==9:
   assert S.expand(g-4*X*(2*K+8*n-639))==0
   subs[K]=k0
  elif k==10:
   assert S.expand(g-8*X*(U-u0))==0
   subs[U]=u0
  elif k==11:assert S.expand(g-16*(W-X*w0))==0
k0=-(8*n-639)/2
u0=3*(2*n**2-63*n+29664)/4
w0=(232*n**2+20328*n-3135061)/16
