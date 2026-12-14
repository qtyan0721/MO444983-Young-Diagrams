from math import prod
from sympy.polys.rings import ring
from sympy import GF
R,*V=ring("n,x,a,b,c,d,e,f,g,h,l,o,z,u,v,w,y,j,q0,t0",GF(13))
n,x,a,b,c,d,e,f,g,h,l,o,z,u,v,w,y,j,q0,t0=V
M=[0,n,x,a,b,c,d,e,f,g,h,l,o]
D=[0,0,0,0,1,0,u,v,w,y,j,q0,t0]
P=[m+z*l for m,l in zip(M,D)];Q=[m-z*l for m,l in zip(M,D)]
def terms(k):
 for I,q in L[k].items():
    if I==(13,) and k==13:continue
    r=q.numerator*pow(q.denominator,-1,13)%13
    if r:yield tuple(1+(i-1)%12 for i in I),r
 if k==13:
    for i in range(1,12):yield (i,12-i),7
    for i in range(1,13):
        yield (i,),-sum((k**13-k)//13*pow(k,12-i,13) for k in range(-6,7) if k)%13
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
import pickle
def init(second=False):
 global L,P,Q
 L=pickle.load(open('L','rb'))
 substitutions.clear()
 if second:
    mm=[0,n,0,a,x,c,d,e,f,g,h,l,o]
    dd=[0,0,0,0,0,0,1,0,u,0,w,v,j]
 else:mm,dd=M,D
 if not second:mm=[m*x if i in [6,8,10,12] else m for i,m in enumerate(mm)]
 P=[m+z*r for m,r in zip(mm,dd)];Q=[m-z*r for m,r in zip(mm,dd)]
