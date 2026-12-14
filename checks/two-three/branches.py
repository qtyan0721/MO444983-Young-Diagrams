"""Branches of the characteristic zero proof where D or W vanishes."""
from generic import *
from itertools import combinations
J=2*K-8*n+165
Y=n*n-48*n+330+4*K
k0=-(n**3-33*n*n+513*n+15741)/(6*(n+15))
def dd(f):
 v=S.cancel(simp(f).subs({B:-X*t/(2*n),H:X/n},simultaneous=True)/X)
 a0,b0=v.as_numer_denom()
 assert S.Poly(b0,n,X).length()==1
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
  nn.append(S.Poly(num,n).primitive()[1].as_expr())
 assert S.gcd_list(nn)==n**3
 print("D=0 reduced gcd n^3")
V=V1
kw=S.solve(W0,K)[0]

def wz(ps):
 p=S.Poly(C0.subs(K,kw)/n,y,n).clear_denoms(convert=True)[1].as_expr()

 a=[]
 for f in ps[:3]:
  # D, n and all scalar factors are units in this branch.
  g=S.cancel(f.subs(K,kw)/D0.subs(K,kw)).as_numer_denom()[0]
  g=S.Poly(g,V,T,y,n)
  while g.rem(S.Poly(n,V,T,y,n))==0:g=g.exquo(S.Poly(n,V,T,y,n))
  g=g.primitive()[1].as_expr()
  assert S.Poly(g,V,T).total_degree()==1
  a.append([g.coeff(V),g.coeff(T),g.subs({V:0,T:0})])
 out=[]
 for m in [S.det(S.Matrix(a))]:
  out.append(m)
 for u,v in combinations(a,2):
  m=S.Matrix([u,v]).transpose()
  i,j,k=m[:,0].cross(m[:,1])
  out.append(j*j-i*k*y)
 P=[]
 for q in out:
  f=S.Poly(S.resultant(p,q,y),n)

  P.append(f.primitive()[1].as_expr())
 assert S.expand(S.gcd_list(P)-A3**3)==0
 q=[raw(f) for f in [p]+out]
 d=raw(S.cancel(D0.subs(K,kw)))
 r=over(A3,q,0)
 assert r and r==over(A3,q+[d**2],0)
 print('W=0 reduced gcd',A3,'only D=0')
