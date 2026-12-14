"""From the two quadratic factors to the three-variable projection."""
from cert import S,Q,n,X,h,K,V,I,B8,A,Z
t,s=S.symbols('t s')
a,b=(n+t)/2,(n-t)/2
c,d=s/2+(n*t-X)/4,s/2-(n*t-X)/4
def powers(a,c):
 l=[2,a]
 for j in range(2,9):l.append(S.expand(a*l[-1]-c*l[-2]))
 return l
m=[S.expand(i-j) for i,j in zip(powers(a,c),powers(-b,d))]
k=S.expand((4*m[3]-6*n*n-531*n-31482)/180)
z=S.expand((2*m[4]-(8*n+165)*X)/8)
def red(a,c):
 u=a**3-2*a*c+a*K-8*X
 v=c*c-(a*a+K)*c
 return u,v,-(a+h)*u-v,u*(h*h+a*h+c)
u,v,j,r=red(a,c)
o,w,i,q=red(-b,d)
L=2*K+8*n-639
g=8*(m[6]+6*K*z)+X*(8*K*n+2117*K-84*n*n-4252*n+891149)
pol=[j-i+2*z,r-q,r+q+4*X*L,g-2*X*L*h*h]
H,B=S.symbols('H B')
def simp(f):
 return S.expand(f.subs({h:(H-t)/2,s:K+(n*n+t*t)/4-B},simultaneous=True))
D,E,y,T,W,V1=S.symbols('D E y T W V1')
D0=K*n+30*K+n**3/12+n*n+n*y/4+Q(177,2)*n+5247
E0=K+n**2/4-12*n+Q(165,2)-y/4
W0=S.expand(4*D0-4*K*n-n**3-n*y)
C0=S.expand((D0+n*E0)*(-n*n+32*n+y)+2*E0**2*n)
def conv(f,sg):
 # D nonzero, n nonzero. X=D/v, t=T/v, v^2=C/W, T^2=y*C/W.
 b0=S.cancel(simp(f).subs({B:(D-X*t/2)/n,H:-X*E/D},simultaneous=True).subs(X,D/V1)*V1**sg)
 num,den=b0.as_numer_denom()
 dd=S.Poly(den,V1,n,D)
 assert len(dd.terms())==1
 assert all(i<=23 for i in S.factorint(abs(int(dd.LC()))))
 deg=dd.monoms()[0][0]
 c0=0
 for (l,m),coef in S.Poly(num,t,V1).terms():
  assert (deg+l-m)%2==0,(sg,deg,l,m,den)
  c0+=coef*y**(l//2)*T**(l%2)*V1**((m-deg-l%2)//2)
 c0,de=S.cancel(c0.subs({D:D0,E:E0})).as_numer_denom()
 print("denominator",S.factor(de),flush=True)
 assert S.Poly(de,V1).length()==1
 assert all(i<=23 for i in S.factorint(abs(int(S.Poly(de,V1).LC()))))
 return S.expand(c0)

def constraints(fs):
    # F has quadratic with root sum -b, G has quadratic with root sum a.
    # Their fourth coefficients after removing -8Xh are i,j.
    assert S.expand(2*pol[0]+(2*h+t)*(n*(K+(n*n+t*t)/4-s)+X*t/2)+X*E0.subs(y,t*t))==0
    assert S.expand(D0.subs({y:t*t,K:k})-(n*(k+(n*n+t*t)/4-s)+X*t/2))==0
    return pol[1:]+[fs[degree].subs({A:(i+j)/2,V:m[5],I:m[7]-56*X*z,B8:m[8],Z:z},simultaneous=True) for degree in [12,13,14]]
def project(f):
    rows=[conv(v,int(j!=0)) for j,v in enumerate(f)]
    assert S.cancel(rows[0]/(D0*(C0-W0*V1))).is_Integer
    assert all(i<=23 for i in S.factorint(abs(int(S.cancel(rows[0]/(D0*(C0-W0*V1)))))))
    return rows[1:]
