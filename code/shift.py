from functools import cache
from fractions import Fraction as F
from collections import Counter
from math import factorial,prod
from itertools import permutations
import sympy as S
@cache
def elem(a,d):
 # 2^d times e_d of half-integers
 if d==0:return 1
 if d<0 or a==0:return 0
 if a>0:return elem(a-1,d)+(2*a-1)*elem(a-1,d-1)
 return elem(a+1,d)-(2*a+1)*elem(a,d-1)
@cache
def det(x,y):
 if not x:return 1
 return sum((-1)**j*elem(x[0],x[0]-b)*det(x[1:],y[:j]+y[j+1:]) for j,b in enumerate(y) if x[0]>=b and (j==0 or x[j]>=y[j-1]))
@cache
def trans(mu,d):
 # sum over additions of total d
 v=mu+(0,)*d
 def rec(i,l,last,A,B):
  if not l:return det(A,B)
  t=0
  for j in range(i,len(v)):
   for h in range(1,min(l,(last if j==i else v[j-1])-v[j])+1):
    b=v[j]-j-1
    t+=rec(j+1,l-h,v[j]+h,A+(b+h,),B+(b,))
  return t
 return rec(0,d,sum(mu)+d,(),())
@cache
def rim(parts):
 if not parts:return {():1}
 n=sum(parts); k=parts[0]
 out=Counter()
 for v,c in rim(parts[1:]).items():
  b=[a-i-1 for i,a in enumerate(v+(0,)*(n-len(v)))]
  for i,a in enumerate(b):
   if a+k in b:continue
   j=sum(t>a+k for t in b)
   p=b[:j]+[a+k]+b[j:i]+b[i+1:]
   out[tuple(t+i+1 for i,t in enumerate(p) if t+i+1)]+=c*(-1)**(i-j)
 return {v:c for v,c in out.items() if c}
def coef(K,parts):
 parts=tuple(sorted(parts,reverse=True));d=K-sum(parts)
 if d<0:return 0
 z=prod(parts)*prod(factorial(i) for i in Counter(parts).values())
 return (-1)**d*S.Rational(sum(c*trans(v,d) for v,c in rim(parts[::-1]).items()),z*2**d)
def parts(t,j=1):
 if not t:yield ()
 for i in range(j,t+1):
  for v in parts(t-i,i):yield (i,)+v
def poly(K):
 p=S.symbols('p0:'+str(K+1))
 return sum(coef(K,v)*prod(p[i] for i in v) for t in range(1,K+1) for v in parts(t))
if __name__=='__main__':
 for i in range(1,9):print(i,poly(i))
