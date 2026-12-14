"""Check that the B8 cutoff cannot be replaced by B7 in the first branch.
The starting construction is the 78-arm family in the Dec 14 descent draft."""
from itertools import product
from fractions import Fraction as Q
from math import prod
import json

def block(c,steps):
    return [[c+sum(i*j for i,j in zip(s,steps)) for s in product([-1,1],repeat=len(steps))
             if prod(s)==sign] for sign in [1,-1]]
def shapes(t):
    # radii doubled
    p,P=block(2*t+200,[1,2,4,8,16,32,64])
    k,K=block(4*t+1,[4,8,16,32])
    v,V=block(80*t+6,[10,16,25])
    f=[20*t-10867]
    return (([143]+v+f+K+P,[113]+V+f+k+P),([143]+v+f+k+p,[113]+V+f+K+p))
def evaluate(shape,add,b):
    a,c=[z+([1] if add else []) for z in shape]
    assert len(a)==len(c)==len(set(a))==len(set(c))==78+add
    assert all(x>0 and x%2 for x in a+c)
    U=[Q(sum(x**j for x in a)-sum((-x)**j for x in c),2**j) for j in range(9)]
    return U,[sum(Q(v)*prod(U[j] for j in p) for p,v in row) for row in b[:9]]
with open('coefficients.json') as f: b=json.load(f)
for t in [2000,2001,3000]:
    for add in [0,1]:
        (u,B),(v,C)=[evaluate(shape,add,b) for shape in shapes(t)]
        assert u[1]==v[1]==500*t+2093+add and u[2]==v[2]==1920
        assert B[:8]==C[:8] and (C[8]-B[8])== -add*1920*(v[4]-u[4])
        assert v[7]-u[7]==14*1920*(v[4]-u[4])!=0
        print('area',u[1],'add',add,'gap U7',v[7]-u[7],'gap B8',C[8]-B[8])
