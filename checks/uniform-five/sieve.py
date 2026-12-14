import base
from base import *
from zeroW import algebra
from projected import elim
def prepare(ps):
 base.Aug=allrows(ps)
 base.Ys=elim(base.Aug)
 base.d0,base.c0,base.w0=map(raw,(D0,C0,W0))
 base.lin0=[raw(u) for u in lines]
 return base.Ys
def certified(ps,num):
 # primitive squarefree parts
 vs=[]
 for p in ps:
  checkunit(p.content())
  v=P([1])
  for u,e in p.factor_squarefree()[1]:v*=u
  vs.append(v)
 print([(v.degree(),v.height_bits()) for v in vs])
 pp=[(0,1),(0,2),(1,2),(1,3),(2,3),(1,4),(0,4),(1,5),(0,5),(0,6),(1,6),(1,7),(0,7),(1,8),(1,9),(1,10)]
 if num=='0':pp=[(0,5),(1,3),(1,0),(4,5),(0,7),(1,8),(0,9),(0,10),(1,11),(0,12)]
 if num=='c' or num=='d':pp=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
 a=0
 for i,j in pp:
  if j>=len(vs):continue
  v=int(vs[i].resultant(vs[j]))
  if not v:continue
  a=gcd(a,v)
  t,b=parts2(a)

  if b.bit_length()<=256:break
 assert a
 return a
def proc(j,fs):
 a=certified(fs,j)
 t,b=parts2(a)
 def test(p):
  m=RC(p)
  g=mgcd([m(f) for f in fs],p)
  print('block',j,p.bit_length(),str(p)[:15],g.degree(),flush=True)
  if j in '012':
   for a in choices(g,p):linepass(int(j),p,m,a)
  elif j in 'cd':
   f=A1 if j=='c' else A2
   for b in choices(g,p):
    nn=mgcd([m(F(f).numer())]+[image(v,m,2,k=b) for v in base.Ys],p)
    for a in choices(nn,p):
     if all(ok(image(v,m,1,n=a)(b),p) for v in base.lin0):testnk(p,m,a,b)
 for r in t+[b]:
  if r>23:split(r,test)
def line(num):
 q=base.Aug
 h=lines[num]
 for p in primes(S.resultant(h.coeff(K),h.subs(K,0),n)):
  assert p==37 and num==1
  linepass(1,37,RC(37),7)
 a=[lin(p,h) for p in q]
 g=reduce(lambda x,y:x.gcd(y),a)
 ex=lin(raw(C0*D0*W0),h)
 allowed=ex*raw(n*h.coeff(K))
 checkunit(g.content())
 b=[v//g for v in a]
 while not (g//g.content()).is_constant():
  z=g.gcd(allowed)
  assert not z.is_constant()
  g=g//z
  a=[f//z for f in a]
 pairs=[(1,2),(1,0),(1,3),(1,4),(1,5),(0,2),(2,5),(5,6),(5,7),(5,8),(5,9),(9,10),(9,12),(10,12),(12,14)]
 us=[uni(r) for i,j in pairs if (r:=b[i].resultant(b[j],0))]
 u=reduce(lambda x,y:x.gcd(y),us)
 checkunit(u.content())
 for f0,e in u.factor()[1]:
  f=sum(int(x)*n**j for j,x in enumerate(f0))
  if f==n or S.rem(h.coeff(K),f,n)==0:continue
  for p in primes(algebra(f,b,ex)):
   m=RC(p)
   for x in choices(m(F(f).numer()).monic(),p):linepass(num,p,m,x)
 fs=sorted([p//u for p in us],key=lambda a:a.degree())
 if num==3:
  assert gcd(*(int(v.resultant(w)) for v,w in combinations(fs,2)))==1
 else:proc(str(num),fs)
 print("line done",num)
def cub():
 for f,j in [(A1,'c'),(A2,'d')]:
  proc(j,algebra(f,base.Ys,raw(S.prod(lines)),1))
  print('cubic done',j)
def solve(p,fs,callback):
 if p==1:return
 m=RC(p)
 a=m([])
 for j,f in enumerate(fs):
  b=m(f)
  while b:
   d=gcd(int(b.leading_coefficient()),p)
   if d>1:
    print('split',p.bit_length(),a.degree(),d.bit_length(),flush=True)
    v=p
    while gcd(v,d)>1:v//=gcd(v,d)
    rest=[P([int(c) for c in h]) for h in (a,b)]+fs[j+1:]
    for u in (v,d):solve(u,rest,callback)
    return
   if a.degree()<b.degree():a,b=b,a;continue
   a,b=b,a%b
  if a.degree()==0:return
 if not a:raise ValueError
 print('test',p.bit_length(),a.degree(),flush=True)
 split(p,lambda u:callback(u,RC(u),RC(u)(P([int(c) for c in a])).monic()))
def examine(p,m,g):
 for a in choices(g,p):cubpass(p,m,a)

def finish(fs,x):
 assert gcd(int(fs[0](-15)),int(fs[1](-15)))>0
 checkunit(gcd(int(fs[0](-15)),int(fs[1](-15))))
 pr,z=parts2(x)
 print('small support',pr,'bits left',z.bit_length(),flush=True)
 for p in pr:
  if p>23:solve(p,fs,examine)
 # Optional divisors from a first pass. Their correctness is never assumed.
 for h in [172829, 27916973162540557807293013013713422580409746024573817, 5446803084749680529831311504335687308645656250290876807292551850732210143821097, 1026597902955402908541689779047719426361351234965111206082001948678612028811881716751, 52156374031969, 429367799426197, 5860312143111873133309921]:
  u=gcd(z,h)
  if u==1:continue
  solve(u,fs,examine)
  while gcd(z,u)>1:z//=gcd(z,u)
 print('remaining bits',z.bit_length(),flush=True)
 solve(z,fs,examine)
 print("final projection done")
