from base import *
def ring_poly(g,idx=0):
 from math import lcm
 den=lcm(*(int(q.denom()) for q in g))
 r=ctx.constant(0)
 for i,t0 in enumerate(g):
  for j,v in enumerate(t0):
   r+=int(v*den)*ctx.gen(idx)**i*ctx.gen(2)**j
 return den,r
def algebra(f,fs,e,idx=0):
 assert S.Poly(f,n).LC()==1
 m=raw(f)
 g=over(f,fs,idx)
 assert g and g==over(f,fs+[e**6],idx)
 d,z=ring_poly(g,idx)
 checkunit(d)
 def divide(b):
  b=b%m
  if len(g)==1:return b
  h=b.degrees()[idx]
  ans=ctx.constant(0)
  for i in range(h,len(g)-2,-1):
   co=ctx.from_dict({tuple(0 if k==idx else l for k,l in enumerate(mm)):v for mm,v in b.terms() if mm[idx]==i})
   xx=co*ctx.gen(idx)**(i-len(g)+1)
   ans=d*ans+xx
   b=(d*b-xx*z)%m
  assert not b
  return ans%m
 qs=[divide(u) for u in fs]
 r=0
 if idx==1:
  vs=[v.resultant(m,2) for v in qs]
  us=[P([int(v[0,j,0]) for j in range(v.degrees()[1]+1)]) for v in vs if v]
  assert reduce(lambda x,y:x.gcd(y),us).degree()==0
  return us
 for i,v in enumerate(qs):
  for u in qs[:i]:
   if not u or not v:continue
   if not u.degrees()[idx] and not v.degrees()[idx]:res0=u
   else:res0=v.resultant(u,idx)
   if res0:r=gcd(r,int((res0%m).resultant(m,2)[0,0,0])) if res0%m else r
  if i>=5 and r and r.bit_length()<2000:break
 assert r
 return r*d
V=V1
kw=S.solve(W0,K)[0]
def run(ps):
 p=raw(S.cancel(C0.subs(K,kw)/n))
 checkunit(p.content())
 p=p//p.content()
 ff=[]
 for f in ps:
  num,den=S.cancel(f.subs(K,kw)/D0.subs(K,kw)).as_numer_denom()
  checkunit(den)
  q=S.Poly(num,V,T,y,n)
  while q.rem(S.Poly(n,V,T,y,n))==0:q=q.exquo(S.Poly(n,V,T,y,n))
  v,q=q.primitive()
  checkunit(v)
  ff.append({(i,j):raw(z) for (i,j),z in S.Poly(q.as_expr(),V,T).terms()})
 a=[(q[(1,0)],q[(0,1)],q[(0,0)]) for q in ff[:3]]
 out=[]
 for u,v in combinations(a,2):
  i=u[1]*v[2]-u[2]*v[1];j=u[2]*v[0]-u[0]*v[2];k=u[0]*v[1]-u[1]*v[0]
  out.append(j*j-i*k*raw(y))
  for z in ff:
   assert all(l+m<=2 for l,m in z)
   r=sum(c*i**l*j**m*k**(2-l-m) for (l,m),c in z.items())
   if r:out.append(r)
 us=[uni(r) for v in out if (r:=p.resultant(v,0))]

 gg=reduce(lambda a,b:a.gcd(b),us)
 print("common W",gg.content().bit_length(),parts2(int(gg.content()))[0]);checkunit(gg.content())
 assert gg//gg.content()==F(A3).numer()**4
 checkunit(algebra(A3,[p]+out,raw(S.cancel(D0.subs(K,kw))),0))
 us=[u//gg for u in us]
 b=0
 for i,v in enumerate(us):
  for u in us[:i]:b=gcd(b,int(v.resultant(u)))
  if i>=5 and b and b.bit_length()<4000:break
 for r in primes(b):
  m=RC(r)
  for x in choices(mgcd([m(u) for u in us],r),r):
   if not x:continue
   def image(f):
    return m([sum(int(c)*pow(x,j,r) for (l,k,j),c in f.terms() if l==i) for i in range(f.degrees()[0]+1)])
   for yy in choices(image(p).monic(),r):
    if not image(raw(S.cancel(D0.subs(K,kw))))(yy):continue
    eq=[{t:int(image(g)(yy)) for t,g in z.items()} for z in ff]
    for vv in range(1,r):
     for tt in S.sqrt_mod(vv*yy,r,all_roots=True):
      assert any(sum(c*vv**l*tt**j for (l,j),c in z.items())%r for z in eq),(r,x,yy,vv,tt)
 print('W done')
