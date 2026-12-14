from model import *
from functools import reduce
from flint import fmpz_mpoly_ctx
ctx=fmpz_mpoly_ctx.get(('y','K','n'))
def fp(f,g=(y,K,n),ct=ctx):
 p=S.Poly(f,*g,domain=S.QQ)
 den,u=p.clear_denoms(convert=True)
 checkunit(den)
 return ct.from_dict({m:int(c) for m,c in u.terms()}),int(den)
def raw(f):return fp(f)[0]
def norm(f,ex):
 if not f:return f
 checkunit(f.content())
 f=f//f.content()
 for t0 in ex:
  while True:
   k,r=divmod(f,t0)
   if r:break
   f=k
 return f
def expr(z):
 return sum(int(v)*y**i*K**j*n**k for (i,j,k),v in z.terms())
A1=n**3-57*n**2+2070*n+44496
A2=n**3-9*n**2+378*n+8316
A3=n**3+39*n**2-1611*n-24057
lines=[90*K+n**3-9*n*n+18*n+15741,6*K*n+180*K+2*n**3-90*n*n+2943*n+31482,2*K-8*n+165,6*K*n+90*K+n**3-33*n*n+513*n+15741]
def allrows(ps):
 c0,dc=fp(C0);w0,dw=fp(W0);d=raw(D0);N=raw(n)
 C=c0*dw;W=w0*dc
 pairs=[]
 for f in ps:
  p=S.Poly(f,T,V1,y,K,n,domain=S.QQ).clear_denoms(convert=True)[1]
  v=p.degree(V1)
  a,b=ctx.constant(0),ctx.constant(0)
  for (i,j),z0 in S.Poly(p.as_expr(),T,V1).terms():
   assert i<=1
   q0=raw(z0)*C**j*W**(v-j)
   if i:b+=q0
   else:a+=q0
  g=a.gcd(b)
  assert (g//g.content())==(d//d.content())
  checkunit(g.content())
  pairs.append((a//g,b//g))
 pp=[]
 for i,(a,b) in enumerate(pairs):
  for r in [a*a*W-b*b*raw(y)*C]+[a*s-b*u for u,s in pairs[i+1:]]:
   pp.append(norm(r,[v//v.content() for v in (C,W,d,N)]))
 return pp
def lin(p,h):
 b=h.coeff(K);a=-h.subs(K,0)
 d=p.degrees()[1]
 u,v=raw(a),raw(b)
 return sum((raw(y)**j*raw(n)**l*u**k*v**(d-k)*int(c) for (j,k,l),c in p.terms()),ctx.constant(0))
from flint import fmpq_poly as QP
def F(g):return QP([int(i) for i in S.Poly(g,n).all_coeffs()[::-1]])
def over(f,fs,idx=1):
 m=F(f)
 def trim(a):
  while a and not a[-1]:a.pop()
  return a
 def monic(a):
  if not trim(a):return []
  g,b,_=a[-1].xgcd(m)
  assert g==1
  return [(x*b)%m for x in a]
 def poly(u):
  a=[QP() for i in range(u.degrees()[idx]+1)]
  for mm,c in u.terms():
   assert mm[1-idx]==0
   a[mm[idx]][mm[2]]=int(c)
  return monic([i%m for i in a])
 def R(a,b):
  a=a[:]
  while len(a)>=len(b):
   c=a[-1]
   for j,v in enumerate(b):
    i=len(a)-len(b)+j
    a[i]=(a[i]-c*v)%m
   trim(a)
  return monic(a)
 a=[]
 for p0 in fs:
  b=poly(p0)
  while b:a,b=b,R(a,b)
  if len(a)==1:break
 return a
from math import gcd
from itertools import combinations
from flint import fmpz_poly as P
def uni(f):
 assert f.degrees()[:2]==(0,0),f.degrees()
 return P([int(f[0,0,i]) for i in range(1+f.degrees()[2])])
from flint import fmpz_mod_poly_ctx as RC
class Split(Exception):pass
def unit(i,p):
 g=gcd(i,p)
 if g>1:raise Split(g)
 return pow(i,-1,p)
def mgcd(polys,p):
 a=RC(p)([])
 for b in polys:
  while b:
   u=unit(int(b.leading_coefficient()),p)
   b=b*u
   a,b=b,a%b
  if a.degree()==0:break
 return a
def split(p,fun):
 if p==1:return
 try:fun(p)
 except Split as g:
  u=g.args[0]
  assert 1<u<p and p%u==0
  split(u,fun)
  v=p
  while gcd(v,u)>1:v//=gcd(v,u)
  split(v,fun)
def image(f,m,z,k=None,n=None):
 md=int(m.modulus())
 l=[0]*(f.degrees()[z]+1)
 for (a,b,c),v in f.terms():
  assert z==0 or not a
  assert k is not None or z==1 or b==0
  assert n is not None or z==2 or c==0
  l[(a,b,c)[z]]+=int(v)*(pow(k,b,md) if k!=None else 1)*(pow(n,c,md) if n!=None else 1)
 return m(l)
def choices(g,p):
 if g.degree()==0:return []
 if g.degree()==1:return [int(-g[0])]
 if g.degree()>1:
  d=mgcd([g,g.derivative()],p)
  if 0<d.degree()<g.degree() and d.degree()<p and gcd(p,S.factorial(g.degree()))==1:
   return choices(g//d,p)
 if 1<p<2**96 and not S.isprime(p):raise Split(int(next(iter(S.factorint(p)))))
 if g.degree()>1 and fmpz(p).is_prime():
  return [int(v) for v,j in g.roots()]
 if g.degree()<0 and p<1100:return range(p)
 raise RuntimeError(('need roots',p.bit_length(),g.degree(),str(g)[:90]))
def ok(u,p):
 g=gcd(int(u),p)
 if g==p:return False
 if g>1:raise Split(g)
 return True
def getnf(f):return sum(int(v)*n**i for i,v in enumerate(f))
def testnk(p,m,a,b):
 if not ok(a,p) or not ok(image(w0,m,1,n=a)(b),p):return
 ys=mgcd([image(f,m,0,b,a) for f in Aug],p)
 for u in choices(ys,p):
  if ok(image(d0,m,0,b,a)(u),p) and ok(image(c0,m,0,b,a)(u),p):
   raise AssertionError(('survivor',p.bit_length(),a,b,u))
def linepass(j,p,m,a):
 if not ok(a,p):return
 f=image(lin0[j],m,1,n=a)
 if not f:
  assert p in (17,37)
  vs=range(p)
 elif not ok(f[1],p):return
 else:vs=[-int(f[0])*unit(int(f[1]),p)%p]
 for b in vs:testnk(p,m,a,b)
def cubpass(p,m,a):
 if not ok(a,p):return
 g=mgcd([image(f,m,1,n=a) for f in Ys],p)
 for b in choices(g,p):
  if all(ok(image(f,m,1,n=a)(b),p) for f in lin0):testnk(p,m,a,b)

from flint import fmpz
def checkunit(v):
 v=abs(int(v))
 assert v
 for p in [2,3,5,7,11,13,17,19,23]:
  while v%p==0:v//=p
 assert v==1,str(v)[:80]
def primes(v):
 assert v
 for p in S.factorint(abs(int(v))):
  if p>23:
   assert p<10**15 and S.isprime(p)
   yield int(p)
def parts2(x):
 assert x>0
 z=fmpz(x)
 pr=[]
 for p in S.primerange(2,50000):
  if z%p:continue
  w=fmpz(p)
  while z%w==0:
   z//=w;w*=w
  while w>1:
   if z%w==0:z//=w
   w=w.isqrt()
  pr.append(p)
 return pr,int(z)
