from base import *
from itertools import combinations
J=2*K-8*n+165
Y=n*n-48*n+330+4*K
k0=-(n**3-33*n*n+513*n+15741)/(6*(n+15))
def dd(f):
 v=S.cancel(simp(f).subs({B:-X*t/(2*n),H:X/n},simultaneous=True)/X)
 a0,b0=v.as_numer_denom()
 assert S.Poly(b0,n,X).length()==1
 checkunit(S.Poly(b0,n,X).LC())
 p=S.Poly(a0,t,X)
 ans=S.expand(sum(coef*Y**(i//2)*t**(i%2)*X**j for (i,j),coef in p.terms()))
 return ans

def dz(rows):
 assert S.expand(3*D0.subs(y,Y)-lines[-1])==0
 assert lines[-1].subs(n,-15)==-2754
 assert S.expand(lines[-1].subs(K,4*n-Q(165,2))-A2)==0
 assert A2.subs(n,Q(201,4))!=0
 fs=[dd(f) for f in rows[1:]]
 assert S.expand(fs[0].coeff(X,2)+4*J)==0
 R=S.solve(fs[0],X**2)[0]
 print('R',S.factor(R))
 P=[]
 for f in fs[1:]:
  l=S.expand(f).coeff(t)/X
  m=S.expand(f).subs(t,0)
  assert S.expand(f-m-l*X*t)==0
  assert all(not S.expand(k).subs(X**2,R).has(X) for k in (m,l))
  P.append(tuple(S.cancel(S.expand(k).subs(X**2,R).subs(K,k0)) for k in (m,l)))
 rs=[u*u-R.subs(K,k0)*Y.subs(K,k0)*v*v for u,v in P]+[a*b1-a1*b for (a,b),(a1,b1) in combinations(P,2)]
 nn=[]
 for f in rs:
  num,den=S.cancel(f).as_numer_denom()

  assert S.cancel(den/(n+15)**S.degree(den,n)).is_number or S.rem((n+15)**10*A2**6,den,n)==0
  checkunit(S.Poly(num,n).content())
  checkunit(S.Poly(den,n).LC())
  nn.append(S.Poly(num,n).primitive()[1].as_expr())
 assert S.gcd_list(nn)==n**3
 print("D=0 reduced gcd n^3")

 for p in primes(S.together(A2.subs(n,Q(201,4))).as_numer_denom()[0]):
  a=201*pow(4,-1,p)%p
  assert not S.sqrt_mod(a*a-32*a,p,all_roots=True)
 us=[F(S.cancel(v/n**3)).numer() for v in nn]
 b=gcd(*(int(u.resultant(v)) for u,v in combinations(us,2)))
 for p in primes(b):
  m=RC(p)
  for a in choices(mgcd([m(f) for f in us],p),p):
   if not a or (a+15)%p==0:continue
   def ev(f):
    u,v=S.cancel(f.subs(n,a)).as_numer_denom()
    return int(u)*pow(int(v),-1,p)%p
   k=ev(k0)
   if (2*k-8*a+165)%p==0:continue
   for tt in S.sqrt_mod(ev(Y.subs(K,k)),p,all_roots=True):
    for xx in S.sqrt_mod(ev(R.subs(K,k)),p,all_roots=True):
     if xx and all((ev(u)+xx*tt*ev(v))%p==0 for u,v in P):
      print('D candidate',p,a,k,tt,xx)
      raise AssertionError
 print('D done')
