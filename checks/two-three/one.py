"""Exact verification for the 1+4 branch. Use Python 3.11+ with SymPy and assertions enabled."""
from math import gcd, isqrt
from functools import reduce
from cert import S,Q,n,X,K,Z,V,I,B8,A,h,verify,certify
from sympy import expand,cancel,Poly,resultant
t,y=S.symbols("t y")
a,b=(n+t)/2,(n-t)/2
m=lambda j:a**j-(-b)**j
x=n*t
z=(n*n+y-8*n-165)/8
k=(n**3-6*n**2+3*n*y-531*n-31482)/180
l=2*k+8*n-639
e=k+(n*n+y+8*n+165)/4-8*n
D=(n**4+6*n*n*y+y*y)/16+k*(n*n+y)/4-4*n*y
def even(f):
 r=expand(cancel(f)).subs(t**2,y)
 assert not r.has(t)
 return r
assert even(m(4)/(4*x)-(8*n+165)/8)==z
assert expand(even((4*m(3)-6*n*n-531*n-31482)/180)-k)==0
alpha=a**4+k*a*a-8*x*a-x*z
beta=b**4+k*b*b+8*x*b+x*z
assert expand(even((alpha-beta)/x)-e)==0 and expand(even((alpha+beta)/2)-D)==0
g=even(4*(m(6)/x+6*k*z)-(-8*k*n-2117*k+84*n*n+4252*n-891149)/2)
def rows(f):
 v=expand(cancel(f.subs({V:m(5),I:m(7)-56*x*x*z,B8:m(8),Z:x*z,X:x},simultaneous=True)/x))
 assert S.degree(v,h)<=4
 ret=[]
 for j in range(5):
  r=even(v.coeff(h,j)/(t if j%2 else 1))
  if j:r=cancel(r/(2*K+8*n-639))
  assert S.denom(r).is_Integer
  ret.append(r.subs(K,k))
 assert ret[3]==0
 return ret
def clear(r):
 # Keep contents in the later resultants. Remove only denominators and
 # small-prime scalar units, never any potential exceptional characteristic.
 a0,b0=cancel(r).as_numer_denom()
 assert b0.is_Integer and set(S.factorint(abs(int(b0))))<={2,3,5,7,11,13,19}
 c,q=Poly(a0,y,n,domain=S.ZZ).primitive()
 assert set(S.factorint(int(c)))<={2,3,5,7,11,13,19}
 return q.as_expr()
def equations(fs):
 s=rows(fs[12])
 assert s[1]==s[4]==0 and S.diff(s[0],A)==-608
 aa=cancel((s[0].subs(A,0)+s[2]*g)/608)
 E=-(aa+D+y*e/2)
 C=-E+(n*n-y)*e/4-2*n*l
 pol=[g*e-l*C,E**2-y*e*C]
 zero=[g]
 for i in [13]:
  v=rows(fs[i])
  f=v[0].subs(A,aa)
  pol.append(e*(f+v[2]*g)+v[1]*E*l+v[4]*g*C)
  zero.append(f)
 y0=S.solve(l,y)[0]
 pp=[]
 for v in zero:
  num,den=cancel(v.subs(y,y0)).as_numer_denom()
  assert Poly(den,n).length()==1 and set(S.factorint(abs(int(Poly(den,n).LC()))))<={2,3,5,7,11,13,19}
  pp.append(num)
 return [clear(r) for r in pol],pp

def one(fs):
 # Reuse the preceding 1+4 reduction, stopping a row earlier.
 P,Q0=equations(fs)
 assert S.gcd_list(Q0).is_number
 assert S.gcd_list([v.subs(n,-15) for v in P]).is_number
 r=[resultant(P[0],v,y) for v in P[1:]]
 assert S.cancel(S.gcd(*r)/(n*(n+15)**3)).is_number
 print("1+4 characteristic zero projection verified through degree 13")
