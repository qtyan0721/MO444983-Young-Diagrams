"""Verify the two rational log differences and hook identity; SymPy."""
from coefficient import L
from math import comb,prod
import sympy as s
n,x,z,u,v,d,e=s.symbols('n x z u v d e')
# P_j on each side, through j=9. P_3 is centered at its reflected average.
m=[n,x,u,(2*n+41)*x,v,*s.symbols('a5:10')]
delta=[0,0,0,z,0,d,16*x*z,0,e,0]
def side(sign):
 P=[m[i]+sign*s.Rational(1,2)*delta[i] for i in range(10)]
 T=[sum(s.Rational(comb(i,j),2**(i-1-j))*P[j] for j in range(i-1,-1,-2)) for i in range(11)]
 A=[sum(t*prod(T[i] for i in js) for js,t in f.items()) for f in L[:11]]
 H=[P[k]+sum(comb(k,t)*sum((-1)**j*comb(k-t,j)*P[j]*P[k-t-j] for j in range(k-t+1)) for t in range(2,k+1,2)) for k in range(0,9,2)]
 return A,H
a,h=side(1);b,g=side(-1)
for k in range(1,9):assert s.expand(a[k]-b[k])==0
assert s.expand(3*(a[9]-b[9])-3*e+72*d*x+96*n*x*z-7720*x*z)==0
assert s.expand(a[10]-b[10]+45*(a[9]-b[9])+4*x*(6*u*z+90*d-3*n**2*z-265*n*z-15666*z))==0
for k in [0,1,2]:assert s.expand(h[k]-g[k])==0
assert s.expand(h[3]-g[3]+104*x*z)==0
assert s.expand(h[4]-g[4]-e-28*(32*n*x*z-12*x*d-20*(4*n+82)*x*z)+560*x*z)==0
assert not any(8 in js or 10 in js for f in L[:11] for js in f)
print('Degrees 9,10 and the hook identities verified symbolically.')
