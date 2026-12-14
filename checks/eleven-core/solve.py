from math import prod
from sympy.polys.rings import ring
from sympy import GF
R,*V=ring("n,x,a,b,c,d,e,f,g,h,z,u,v,w,y,j",GF(11))
n,x,a,b,c,d,e,f,g,h,z,u,v,w,y,j=V
M=[0,n,x,a,b,c,d,e,f,g,h]
D=[0,0,0,0,1,0,u,v,w,y,j]
P=[m+z*l for m,l in zip(M,D)];Q=[m-z*l for m,l in zip(M,D)]
def terms(k):
 for I,q in L[k].items():
    if I==(11,) and k==11:continue
    r=q.numerator*pow(q.denominator,-1,11)%11
    if r:yield tuple(1+(i-1)%10 for i in I),r
 if k==11:
    for i in range(1,10):yield (i,10-i),6
    for i in range(1,11):
        yield (i,),-sum((k**11-k)//11*pow(k,10-i,11) for k in range(-5,6) if k)%11
def diff(k):
 A=sum(r*(prod(P[i] for i in I)-prod(Q[i] for i in I)) for I,r in terms(k))
 return A.exquo(2*z)
def sub(A):
 for i,q in substitutions:
    A=A.compose(i,q)
 return A
def eliminate(k,t):
 A=sub(diff(k))
 if t is None:return A
 r=A.diff(t)
 print('pivot',k,t,r,flush=True)
 assert r and len(r)==1
 val=t-A.exquo(r)
 assert (r.is_ground or r == x*r.coeff(x)) and val.degree(t)<=0
 assert A == r*(t-val)
 substitutions.append((t,val))
 return val
substitutions=[]
def F(k):
 return sum(r*prod(M[i] for i in I) for I,r in terms(k))
def uses(A,allowed):
 assert all(t in allowed or A.degree(t)<=0 for t in M[1:]),A
def easy_cases():
 # First determine the odd moments 1,3,5 and x^2.
 uses(F(3)-4*a,[n])
 uses(F(4)-3*x**2,[n,a])
 uses(F(5)-9*c,[n,x,a])
 # x=0. Determine 7, b^2, 9, then all even moments after one sign choice.
 Z=lambda k:F(k).compose(x,R.zero)
 uses(Z(7)-8*e,[n,a,c])
 uses(Z(8)-7*b**2,[n,a,c,e])
 uses(Z(9)-5*g,[n,a,b,c,e])
 odds=[n,a,c,e,g]
 for l in range(4,11,2):
    def cut(k):
        A=Z(k)
        for r in range(4,l,2):A=A.compose(M[r],R.zero)
        return A
    uses(cut(2*l)-M[l]**2*pow(2*l,-1,11),odds)
    for t in range(l+2,11,2):
        k=l+t+1
        uses(cut(k)-M[l]*M[t]*(-1 if k==11 else -2),odds+M[l:t:2])
 # x nonzero and b common. First e, then d,g by an invertible 2 by 2 system.
 uses(F(7)-8*e,M[1:6])
 uses(F(9)-9*x*d-5*g,[n,x,a,b,c,e])
 uses(F(10)-5*x*d-6*g,[n,x,a,b,c,e])
 assert (9*6-5*5)%11==7
 uses(F(11)+x*f,[n,x,a,b,c,d,e,g])
 uses(F(13)+2*x*h,M[1:10])
 print("Easy branches passed")
