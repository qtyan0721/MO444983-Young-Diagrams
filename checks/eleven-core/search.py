"""Exhaustive search in six field variables. Small factors reduced at each step."""
from itertools import product
from collections import Counter
from solve import *
import solve
import numpy as np
def evaluate(A,args):
 vs=[n,x,a,w,j,z]
 assert all(t in vs or A.degree(t)<=0 for t in V)
 r=np.zeros(len(args),dtype=np.int64)
 for idx,coeff in A.items():
    term=int(coeff)
    for col,t in enumerate(vs):
        for _ in range(idx[V.index(t)]):
            term=(term*args[:,col])%11
    r=(r+term)%11
 return r
def charge(m):
 c=[-sum(pow(k,10-i,11)*r for i,r in enumerate(m,1))%11 for k in range(-5,6)]
 c=[(i+5)%11-5 for i in c]
 c[5]-=sum(c)
 assert all(sum(k**i*b for k,b in zip(range(-5,6),c))%11==r for i,r in enumerate(m,1))
 return tuple(c)
def search(L):
 solve.L=L
 substitutions.clear()
 easy_cases()
 args=np.array(list(product(range(11),range(1,6),range(11),range(11),range(11),range(1,6))),dtype=np.int64)
 print('free tuples',len(args))
 for k,t in enumerate([v,b,y,u,d,c,f,e,h,None,g,None,None,None],7):
    A=eliminate(k,t)
    if t is None:
        args=args[evaluate(A,args)==0]
        print('survivors',k,len(args))
 assert len(args)==28
 left,right=[np.array([evaluate(sub(A),args) for A in m[1:]]).T.tolist() for m in [P,Q]]
 for l,r in zip(left,right):
    assert l[1]==r[1]!=0 and l[3]!=r[3]
    for k in range(1,21):
        assert sum(co*(prod(l[i-1] for i in I)-prod(r[i-1] for i in I)) for I,co in terms(k))%11==0
 return [(charge(l),charge(r)) for l,r in zip(left,right)]
