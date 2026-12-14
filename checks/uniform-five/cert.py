"""Residual test. Uses the same interpolation and arithmetic as check.py."""
import check as C
from check import S,Q,obs,n,X,U,V,W,K,Y,Z
from functools import cache
C.data=C.json.load(open('through14.json'))
h,A,L,R,I,D=S.symbols('h A L R I D')
B6,B8=S.symbols('B6 B8')
def verify():
 # Same correctness tests through 14, including the actual size-k dimensions.
 for k in range(1,15):
  if k<=11:assert C.data[str(k)]==C.json.load(open("terms.json"))[str(k)]
  assert all(1<=sum(v)<=k and min(v)>0 and (2**k*C.factorial(k))%int(c.q)==0 for v,c in C.terms(k))
  for i in range(k+1):
   for w in C.parts(i,i):
    P=[0]+[sum((a-j-Q(1,2))**s-(-j-Q(1,2))**s for j,a in enumerate(w)) for s in range(1,k+1)]
    assert obs(P,k)*C.dim(w)==(C.factorial(k) if i==k else 0)
 print("checked all interpolation values through degree 14")
def sums(s):
 r=[5]
 for i in range(1,15):
  r.append(S.expand(-sum((r[i-j] if j<i else j)*d for j,d in [(1,h),(2,K),(3,h*K-8*X),(4,A-8*X*h+s*Z),(5,h*(A+s*Z)+R)] if j<=i)))
 return r
def certify():
 d=[S.expand((j-i)*Q(1,2)) for i,j in zip(sums(-1),sums(1))]
 assert d[4:9]==[-4*Z,0,6*K*Z,-56*X*Z,8*A*Z-8*K**2*Z]
 L=2*K+8*n-639
 u=3*(60*K+2*n**2+177*n+10494)/4
 w=X*(2*L*h**2-8*K*n-2117*K+84*n**2+4252*n-891149)/8
 M=[0,n,X,U,(8*n+165)*X/2,V,B6+d[6],I,B8+d[8]]+list(S.symbols('b9:15'))
 l=[i-j for i,j in zip(M,d)];r=[i+j for i,j in zip(M,d)]
 sub={}
 for k in range(9,15):
  f=S.cancel((obs(r,k)-obs(l,k))/Z)
  f=S.expand(f.subs(sub,simultaneous=True))
  if k==9:
   assert S.expand(f-2*(R+2*X*L))==0
   sub[R]=-2*X*L
  if k==10:
   assert S.expand(f-8*X*(U-u))==0
   sub[U]=u
  if k==11:
   assert S.expand(f-16*(B6+d[6]-w))==0
   sub[B6]=w-d[6]
  if k==12:
   assert S.diff(f,V)==8*X
   assert S.diff(f,A)==-608*X
   from finite import v12
   assert S.expand(48*f-X*v12(A,K,h,n,V,X))==0
   assert not S.expand(f.subs(K,(639-8*n)/2)).has(h)
   assert S.expand(f-f.subs(h,-h))==0
   assert set(f.free_symbols)<={A,h,X,n,K,V,Z}
   sub[V]=S.solve(f,V)[0]
  if k==13:
   assert S.diff(f,B8)==16
   assert S.expand(f-f.subs(h,-h)+32*X**2*L*h)==0
   assert not S.expand(f.subs(K,(639-8*n)/2)).has(h)
   assert set(f.free_symbols)<={A,h,X,n,K,B8,Z}
  if k==14:
   assert S.diff(f,I)==-8*X
   assert set(f.free_symbols)<={A,h,X,n,K,I,Z}
  if k>=12:
   assert (S.denom(S.together(f/X))).is_Integer or k==13
   yield k,f
  if k==13:
   assert S.diff(f,B8)==16
   sub[B8]=S.solve(f,B8)[0]
  print("degree",k,"verified")
if __name__=='__main__':
 verify()
 list(certify())
