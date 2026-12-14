"""No characteristic is discarded for primes >=17 in this branch."""
from model import *
from math import gcd
from itertools import combinations

def supported(c):
 c=abs(int(c))
 assert c
 for f in (2,3,5,7,11,13):
  while c%f==0:c//=f
 assert c==1

def zero(rows):
 # n=0.  X*t=60*K+10494. If t=0 we also have 2*K+165=0.
 supported(10494-30*165)
 st=(3*t**4+8*K*t*t-16*K*K-10320*K-1452132)/(16*t*t)
 ps=[]
 for j,f in enumerate(rows):
  r0=S.cancel(f.subs(n,0).subs({X:(60*K+10494)/t,h:-(K+Q(165,2)+t*t/4)/t},simultaneous=True))
  if not j:
   assert S.cancel(r0/((10*K+1749)*(s-st)))==3
   continue
  num,den=S.cancel(r0.subs(s,st)).as_numer_denom()
  assert S.Poly(den,t).length()==1
  supported(S.Poly(den,t).LC())
  p=S.Poly(num.expand().subs(t**2,y),y,K,domain=S.ZZ)
  c0,p=p.primitive()
  supported(c0)
  v=S.Poly(10*K+1749,y,K)
  while p.rem(v)==0:p=p.exquo(v)
  ps.append(p.as_expr())
 rs=[]
 for f,g in combinations(ps,2):
  q=S.Poly(S.resultant(f,g,y),K)
  c,q=q.primitive()
  supported(c)
  rs.append(q)
 gc=gcd(*(int(a.resultant(b)) for a,b in combinations(rs,2)))
 assert gc==2**796*3**70*7**32*11**32
 print("n=0 degrees",[r.degree() for r in rs],"resultant gcd 2^796 3^70 7^32 11^32")
