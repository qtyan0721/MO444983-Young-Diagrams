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
def one_three():
 # First diagram has one particle at a, one vacancy at -b.
 x=n*t
 A,B=(n+t)/2,(n-t)/2
 F=-B**4-k0*B**2-8*x*B
 G=-A**4-k0*A**2+8*x*A
 m4=A**4-B**4-2*(F-G)
 m6=A**6-B**6+3*k0*(F-G)
 T=-n**2+40*n-1443
 assert S.cancel(m4-(8*n+165)*x/2+x*(t*t-T)/2)==0
 f=n**3-57*n**2+2070*n+44496
 g=n**4-40*n**3+685*n**2+41694*n-804184
 def sub(u):
  h=S.expand(S.cancel(u)).subs(t**2,T)
  assert not h.has(t)
  return S.expand(h)
 assert sub(A**3+B**3-u0)==-f/2
 assert sub(m6/x-w0)==-g/4
 z=S.Symbol("z")
 def disc(j):return S.discriminant(z**4+k0*z**2-8*x*z+j,z)
 delta=S.rem(sub(disc(F)*disc(G)),f,n)
 assert delta==(-20862710362399160120163050765082466944*n**2+
  403331754721004736095584971606525969024*n+
  10118345867233373117515552650138501045504)
 print("1+3 discriminant product reduced",delta)
def two_two():
 def P(u,v):
  s=[2,u]
  for i in range(2,5):s.append(S.expand(u*s[-1]-v*s[-2]))
  return s
 # a,b are sums, c,d and g,f are products for the two diagrams.
 k=k0.subs(n,a+b)
 c=(k+a*a-8*X/a)/2
 f=(k+a*a+8*X/a)/2
 g=(k+b*b-8*X/b)/2
 d=(k+b*b+8*X/b)/2
 A,B,H,I=P(a,c),P(b,d),P(b,g),P(a,f)
 def m(i):return S.factor((A[i]+H[i]-(-1)**i*(B[i]+I[i]))/2)
 assert S.cancel(m(2)-8*X*(a+b)/(a*b))==0
 def reduce(u):
  y,r,v=S.symmetrize(S.cancel(u),[a,b],formal=True)
  assert r==0
  return S.expand(y.xreplace({v[0][0]:n,v[1][0]:8*n}))
 assert reduce(a*b*m(4)/X)==S.expand(8*n*(-k0+8*n))
 assert reduce(m(3)-u0)==-(n**3-33*n**2+864*n+44496)/2
 assert S.expand(-k0+8*n-(8*n+165)/2)==2*(4*n-201)
 print('2+2 symmetric elimination checked')
def eleven():
 # Pair mass <=4. For p=11 only the observations through 8 are used.
 p=11
 seen={};counts=[]
 for w in range(4):
  count=0
  for pos in combinations_with_replacement(range(p),w):
   for neg in combinations_with_replacement([i for i in range(p) if i not in pos],w):
    c=tuple(pos.count(i)-neg.count(i) for i in range(p))
    ct=tuple(-c[-i%p] for i in range(p))
    if ct<c:continue
    count+=1
    m,x,u,y,v,_,r=[sum(j*pow(i,k,p) for i,j in enumerate(c))%p for k in range(1,8)]
    if x>5:x,y=-x%p,-y%p
    key=(m,x,u,v,(r-14*x*y)%p,((2*y-(8*m+165)*x)**2)%p)
    if key in seen:assert seen[key]+w>4,(key,pos,neg)
    if w<3:seen.setdefault(key,w)
  counts.append(count)
 print("11: orbits at weights 0..3",counts)
def sharp():
 p=751
 rng=range(-375,376)
 def make(a,b):
  return [a.count(i%p)-b.count(i%p) for i in rng]
 c=make([610],[278])
 d=make([42,488,694],[19,274,599])
 def area(c):return sum(a*b for a,b in zip(rng,c))+p*sum(a*a for a in c)//2
 def values(c):
  m=[0]+[sum(pow(i,k,p)*j for i,j in zip(rng,c))%p for k in range(1,12)]
  v=[1]
  for k in range(1,12):
   u,b=map(int,obs(m,k).as_numer_denom())
   v.append(u*pow(b,-1,p)%p)
  return v
 for i,s in [(375,-1),(376,1)]:c[i]+=s*p;d[i]-=s*p
 assert area(c)==area(d)==423565834
 l,r=values(c),values(d)
 assert l[:11]==r[:11] and l[11]!=r[11]
 print('751: exact area',area(c),'prefix and final terms',l[:11],l[11],r[11])
if __name__=="__main__":
 certify()
 prefix()
 two_two()
 one_three()
 eleven()
 sharp()
