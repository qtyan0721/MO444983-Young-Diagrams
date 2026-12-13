"""Construct polynomially many formal moments for an infinite family of candidates.
These do not prove existence of an actual partner."""
from mirror import *
from math import lcm
def test(d=5,J=10):
 t=S.symbols('t')
 R=S.Rational
 w=tuple(range(d,0,-1));p=values(w,J+4)
 a=d-R(1,2)
 p=[S.expand(x+(a+t)**i-a**i) for i,x in enumerate(p)]
 y=init(p,2)
 for i in range(len(y)):y[i]=S.sympify(y[i])
 for j in (4,*range(6,J+1,2)):
  if j==4:gen=roots(p,y,2,J)
  else:assert next(gen)==j
  for k in (j,j+3):
   y[k]=S.cancel(y[k])
   assert S.Poly(y[k],t,domain=S.QQ) is not None
   assert S.cancel((y[k] if k==j else y[k]-p[k])/p[2]**(1 if k==j else 2)).is_polynomial(t)
  for i in (j+3,j+4):
   assert S.expand(evalb(p,i)-evalb(y,i))==0
  V=list(integer_moments(y,j+1))
  M=lcm(*(int(c.q) for v in V for c in S.Poly(v,t,domain=S.QQ).all_coeffs()))
  print('d,j,M',d,j,M,flush=True)
  for step in (M,2*M,3*M):
   assert (y[4]-p[4]).subs(t,step)!=0
   assert all(v.subs(t,step).is_integer for v in V)
   if j>=8:assert screen2((d+step,)+w[1:],j,verify=True)==(0,0,0)
if __name__=='__main__':test()
