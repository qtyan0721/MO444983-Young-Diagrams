import json
data=json.load(open("../seven-audit/input/prior/log.json"))
def terms(k): return {tuple(t):Rational(a,b) for t,a,b in data[str(k)]}
from sympy import *
p=symbols("p:15")
l=list(p);X=l[2];n=l[1];m=l[3];V=l[5];W=l[6];Z,R,T=symbols("Z R T")
l[4]=(8*n+165)*X/2
d=[0]*4+[Z,0]+list(symbols("d6:15"))
def eq(k):
 return expand(sum(Rational(c.numerator,c.denominator)*(prod(l[i]+d[i]/2 for i in v)-prod(l[i]-d[i]/2 for i in v)) for v,c in terms(k).items()))
d[7]=14*X*Z
s=solve([eq(i) for i in [9,10]],[d[6],d[9]],dict=True)[0]
d[6],d[9]=s[d[6]],s[d[9]]
d[8]=Z*R
d[11]=solve(eq(11),d[11])[0]
d[10]=Z*T
d[13]=solve(eq(13),d[13])[0]
m=p[3];V=p[5];B=p[8];w=symbols('w')
Q=m/45-n**2/30-177*n/60-Rational(5247,30)
D=64*m-96*n**2+3024*n+163968
assert expand(d[6]+3*Q*Z/2)==0
assert expand(4*d[9]/(9*Z)-X*(-12*Q+16*n-1278))==0
def divide(x):
 return cancel((x/(X*Z)).subs(W,X*w)).expand()
E=divide(eq(12))
print("12",factor(E.coeff(w)))
P=expand(-E.subs(w,0)*D/E.coeff(w)).cancel().expand()
assert expand(E*D-E.coeff(w)*(D*w-P))==0
H=divide(eq(14))
assert H.coeff(B)==-80/X
H=expand(H+80*B/X-m*V/30)
def bound(t,power,**kwargs):
 # weights in units M=m^(1/3). For monomials below the target weight, use 1/M<=u
 scale={n:(4,1),m:(1,3),V:(1,5),p[7]:(1,7),B:(1,8),X:(2,2),R:(Rational(50,1000),5),T:(Rational(23,100),7),w:(7,3)}
 if kwargs:scale[X]=(10000,0)
 ans=0
 for ex,c in Poly(t,*scale).terms():
  coef=abs(c);de=power
  for i,(v,h) in zip(ex,scale.values()):coef*=v**i;de-=h*i
  assert de>=0
  ans+=coef*u**de
 return ans
q7=divide(4*d[11]/11)
q9=expand(4*d[13]/(13*Z)).subs(W,w*X)
assert E.coeff(w)==expand(-D/11520)
u=Rational(1,1500)
assert bound(Q-m/45,3)<Rational(1,45)-Rational(1,46)
assert Rational(331,100)**3>36
assert Rational(4*46,3)<62
u=Rational(1,3800)
assert 2*(Rational(12,44)+64*u**2+1278*u**3)<2
assert 46*(2+37+80*u)*u < Rational(1,2)
a=Rational(7,5)
assert 1+3*Rational(1,2)<a**3
assert a**2<2
assert max(a**4+12+16*a,12*a**2+16*a+12)<24*Rational(5,2)
r4=Rational(1,40)
r6=Rational(9,100)
assert Rational(1,44)+a*16*u**2+5*u/2 < r4
assert 2*a*u+r4+11*16*u**2+Rational(5,88)+6*u<r6
assert 2*r4<=Rational(50,1000) and 5*r6/2<=Rational(23,100)
assert bound(D-64*m,3)<1 and bound(P,6)<441
for M0,limit,Xmax in [(3800,45,16000),(46000,5,10000)]:
 u=Rational(1,M0)
 print(M0, 'upper bounds for |P|/M^6 and |H|/M^8',float(bound(P,6)),float(bound(H,8)))
 assert bound(H,8)<Rational(limit,10000)
 assert (Rational(100,331)/30-Rational(limit,10000))/80>1/Integer(Xmax)
assert bound(q7,5)<Rational(1,2)
assert bound(q9,8,strong=True)<9
assert 10000*(Rational(12,44)+64*u**2+1278*u**3)<3000
q3,q5,q7,q9=80000*u*u,3000*u,5000*u,9
v,w0,j=4,35,800
rows=[46*(5*q3+q5+w0*u),46*(40*q3+5*q5+q7+v*r4+j*u),
      46*(40*q3+40*q5+5*q7+q9+v*r6+w0*r4)]
print('row bounds',list(map(float,rows)))
assert all(x<y for x,y in zip(rows,[v,w0,j]))
assert j+(v+80000*u)*62*u/8<801
h3=3*v
h5=5*w0+5*h3+v*8
h7=7*801+5*h5+v*10+40*h3+8*w0
assert 1+h3*u**2<Rational(11,10)**3
c=[0,4,54,1110]
assert h3<=3*c[1] and h5<=5*c[2] and h7<=7*c[3]
K=sum(binomial(i,k)*Rational(5,4)**(i-k)*c[k] for i in range(4) for k in range(i+1))
print('odd powers',h3,h5,h7,'integral constant',K)
assert K<1500
eta=Rational(3,1000)
assert eta**3/4<Rational(83,10**6)**2 and Rational(5,32)**2<1000**2*eta**3
for k in range(4):
 coef=prod((Rational(7,2)-i)/(i+1) for i in range(k))
 assert coef**2*Rational(5,4)**(7-2*k)<49
A=1500*1000*u**2+6*Rational(83,10**6)
assert (16+Rational(165,2)*u)*10000<170000
upper=(4*A+170000*u**3)**2+8*1500*7*u**2
print('J upper',float(upper))
assert upper<Rational(1,10000)
from math import comb
primes=[11,13,17,19,23,29,31,37,41,43,47,53]
base=1440*prod(i for i in primes if i!=47)
assert [r for r in range(-23,24) if r*base%47 in (0,15)]==[-23,0]
bounds=[4*1500**6,124*3800**5,16000*62*46000**3]
assert max(bounds)<23*base==109356933005525256480
print('z bounds',bounds,'minimum',23*base)
print('3 vs 4 input pairs',sum(comb(comb(i+2,3),2) for i in primes))
