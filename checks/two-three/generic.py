"""Exact characteristic zero projection. Only one final coprimality test uses reduction at 1000003."""
from model import *
from functools import reduce
from flint import fmpz_mpoly_ctx
ctx=fmpz_mpoly_ctx.get(('y','K','n'))
def fp(f,g=(y,K,n),ct=ctx):
 p=S.Poly(f,*g,domain=S.QQ)
 den,u=p.clear_denoms(convert=True)
 return ct.from_dict({m:int(c) for m,c in u.terms()}),int(den)
def raw(f):return fp(f)[0]
def norm(f,ex):
 if not f:return f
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
from flint import nmod_mpoly_ctx,nmod_poly
p=1000003
mc=nmod_mpoly_ctx.get(('y','K','n'),p)
def mod(f):return mc.from_dict({m:int(v)%p for m,v in f.terms()})
def unmod(f):return nmod_poly([int(f[(0,0,i)]) for i in range(f.degrees()[2]+1)],p)
def special(q,h):
 # Under this linear condition b*K+a=0, eliminate K homogeneously.
 assert S.gcd(h.coeff(K),h.subs(K,0),n)==1
 a=[lin(p,h) for p in q]
 g=reduce(lambda x,y:x.gcd(y),a)
 ex=lin(raw(C0*D0*W0),h)
 allowed=ex*raw(n*h.coeff(K))
 # Only discard a factor known nonzero.
 while not (g//g.content()).is_constant():
  z=g.gcd(allowed)
  assert not z.is_constant()
  g=g//z
  a=[f//z for f in a]
 print('line',h,flush=True)
 pairs=[(1,2),(1,0),(1,3),(1,4),(1,5),(0,2),(2,4),(4,5),(4,6),(4,7),(7,8),(7,9),(8,9)]
 u=reduce(lambda x,y:x.gcd(y),(a[i].resultant(a[j],0) for i,j in pairs))
 for f,e in S.factor_list(expr(u))[1]:
  if f==n or S.rem(h.coeff(K),f,n)==0:continue
  r=over(f,a,0)
  print('  n-factor',f,'gcd degree',len(r)-1,flush=True)
  assert r and r==over(f,a+[ex**6],0)
def project_y(q):
 out=[]
 for j in [2,0,3]:
  r=q[1].resultant(q[j],0)
  for f in lines+[W0,n]:
   v=raw(f)
   v=v//v.content()
   r=norm(r,[v])
  print('eliminated y',r.degrees(),len(r),flush=True)
  out.append(r)
 return out
def generic(ps):
 q=allrows(ps)
 for h0 in lines:special(q,h0)
 a,b,c=project_y(q)
 for f in [A1,A2]:
  g=over(f,[a,b,c])
  assert g and g==over(f,[a,b,c,raw(S.prod(lines))])
  print('cubic',f,'gcd degree',len(g)-1,flush=True)
 print('computing integral resultant',flush=True)
 R=a.resultant(b,1)
 assert R.degrees()==(0,0,1080)
 U=R//raw(n**30*A1**8*A2**12)
 assert U*raw(n**30*A1**8*A2**12)==R
 assert U.degrees()==(0,0,990)
 assert S.isprime(p) and mod(U).degrees()==U.degrees()
 assert mod(a).degrees()==a.degrees() and mod(c).degrees()==c.degrees()
 v=unmod(mod(a).resultant(mod(c),1))
 assert v.degree()==1488 and unmod(mod(U)).gcd(v).degree()==0
 print('generic branch certified',flush=True)
