"""Exact reconstruction from normalized terminal observations. The default small-size
backend expands shifted Schur polynomials. An alternative is implemented in pf.py."""
from mirror import evalb,integer_moments,values,F
from math import isqrt, factorial
from functools import cache
from fractions import Fraction
import sympy as S

def sqrtq(v):
 if v<0:return None
 a,b=isqrt(v.numerator),isqrt(v.denominator)
 return F(a,b) if a*a==v.numerator and b*b==v.denominator else None

def pade(p,d):
 # R=prod(1+b t)/prod(1-a t) via Newton recurrence and Pade
 L=2*d
 h=[F(1)]
 for i in range(1,L+1):
  h.append(sum(p[j]*h[i-j] for j in range(1,i+1))/i)
 rows=[[h[i-j] for j in range(1,d+1)]+[-h[i]] for i in range(d+1,L+1)]
 R,piv=S.Matrix(rows).rref()
 if d in piv:return None
 den=[F(1)]+[F(0)]*d
 for i,j in enumerate(piv):den[j+1]=F(R[i,d])
 num=[sum(den[j]*h[i-j] for j in range(i+1)) for i in range(d+1)]
 t=S.symbols('t')
 a,b=S.fraction(S.cancel(sum(v*t**i for i,v in enumerate(num))/sum(v*t**i for i,v in enumerate(den))))
 def extract(g):
  g=S.Poly(g,t)
  roots=g.ground_roots()
  if len(roots)!=g.degree():return None
  v=[1/F(x) for x in roots]
  if not all(x.denominator==2 for x in v):return None
  return set(v)
 return extract(b),extract(a)

def decode(p,n,d):
 L=2*d
 for side in range(2*d+2):
  sq=values((side,)*side,L)
  pair=pade([v-u for v,u in zip(p,sq)],d)
  if pair is None:continue
  pos,neg=pair
  if pos is None or neg is None or len(pos)!=len(neg):continue
  A={F(2*i+1,2) for i in range(side)}
  B={-x for x in A}
  A=(A-neg)|{x for x in pos if x>0}
  B=(B-pos)|{x for x in neg if x<0}
  if len(A)!=len(B) or not A or sum(A)-sum(B)!=n:continue
  A=sorted((int(x-F(1,2)) for x in A),reverse=True)
  B=sorted((int(-x-F(1,2)) for x in B),reverse=True)
  w=tuple(v+i+1 for i,v in enumerate(A))+tuple(sum(t+i>=j for i,t in enumerate(B)) for j in range(len(B),B[0]+1))
  m=isqrt(2*n)
  if values(w,m)==p[:m+1]:return w
 return None

def reconstruct(n,B,engine=evalb,trace=None):
 # B callable. Assume n>0 and data originate from some diagram, or validate separately.
 if n==0:return [()]
 if n==1:return [(1,)]
 d=isqrt(n//2);L=2*d;K=2*L
 def obs(i):
  if trace is not None:trace.add(i)
  return F(B(i)) if i<=n else F(0)
 p=[F(0)]*(K+1);p[1]=F(n)
 r=None
 for k in range(3,K+1):
  if k%2:
   p[k]=k*(obs(k)-engine(p,k))
  elif k%4==0:
   sq=k*(obs(k)-engine(p,k))
   if sq:
    r=k//2
    p[r]=sqrtq(sq)
    if p[r] is None:return []
    break
 if r is None or r==L:candidates=[p]
 else:
  p[2*r+1]=(2*r+1)*(obs(2*r+1)-engine(p,2*r+1))
  candidates=[p]
  for j in range(r+2,L+1,2):
   a=r+j+1
   new=[]
   for h in candidates:
    def fill(x):
     u=h.copy();u[j]=x
     u[a]=a*(obs(a)-engine(u,a))
     return u
    def diff(x):return engine(fill(x),a+1)-obs(a+1)
    z=diff(F(0));l=diff(F(1))-z
    if j==r+2:
     A=F(1,2*j);l-=A
     disc=sqrtq(l*l-4*A*z)
     if disc is None:continue
     roots={(-l+disc)/(2*A),(-l-disc)/(2*A)}
    else:
     assert l==-r*(4*j+r+4)*h[r]/2
     roots={-z/l}
    for x in sorted(roots):
     u=fill(x)
     if all(v.denominator==1 for v in integer_moments(u,j+1)):
      new.append(u)
   candidates=new
 W=[decode(u,n,d) for u in candidates]
 # For consistent data we still recheck the full required prefix.
 out=[]
 for w in W:
  if w is None:continue
  kmax=K if r is None or r==L else r+L+2
  pv=values(w,kmax)
  if all(engine(pv,k)==obs(k) for k in range(2,kmax+1)):out.append(w)
 return out
