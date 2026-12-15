"""Exact tests for cluster cancellation and sparse extraction. Python 3."""
from fractions import Fraction as Q
from itertools import combinations,product
from math import prod
from random import Random

def lattice():
    states={(a-b+c-d,a+b-c-d) for a,b,c,d in product(range(2),repeat=4) if a+b+c+d}
    tests=0
    for n in (1,2,3):
        vs=[list(zip(*v)) for v in product(states,repeat=n) if sum(i for i,j in v)==0]
        for r in combinations(range(1,24,2),n):
            for s,u in vs:
                tests+=1
                if sum(a*b for a,b in zip(r,s))==sum(a*b for a,b in zip(r,u))==0:
                    assert not any(s)
    # Four distinct, clustered half-integers. A local pattern, not full shapes.
    s=[1,-1,-1,1]; u=s
    assert all((a,b) in states for a,b in zip(s,u))
    for h in [1,11,100001]:
        r=[h+2*i for i in range(4)]
        assert sum(s)==sum(a*b for a,b in zip(r,s))==sum(a*b for a,b in zip(r,u))==0
        assert sum(a*a*b for a,b in zip(r,s))==16
    print("local cases through size 3",tests,"size 4 obstruction OK")

def shapes(N,lo=1):
    if N==0:yield ()
    for i in range(lo,N+1):
        for t in shapes(N-i,i):yield (i,)+t
def rank():
    k=0
    for M in range(1,34):
        for m in shapes(M):
            q=len(m)
            a=[v-2 if v>=4 else 0 for v in m]
            big=sum(1+max(a[i],a[j]) for j in range(q) for i in range(j+1))
            if max(a):assert 2*big<=M*M-M-6
            for h in (3,4,10):
                L=M+h; J=max(4*L-7,(L*L-L-2)//2); b=2*L-2
                assert b-h+1-(M-1)==L and b+L-1<=J
                good=J-(b+h)+1-(M-1)
                assert good>= (big if max(a) else q)
                assert J>=2*h-2 and J+1-(2*h-1)>=M
                k+=1
    print("multiplicity and index cases",k)
def solve(A):
    n=len(A)
    for i in range(n):
        assert A[i][i]
        A[i]=[t/A[i][i] for t in A[i]]
        for j in range(n):
            if j!=i:A[j]=[a-A[j][i]*b for a,b in zip(A[j],A[i])]
    return [row[-1] for row in A]
def sparse():
    rng=Random(444983)
    k=0
    for L in range(2,9):
        for p in (5,16,40):
            u=Q(1,2**p)
            x=[u**(i+1) for i in range(L//2)]+[1-(i+1)*u for i in range(L-L//2)]
            for _ in range(5):
                idx=sorted(rng.sample(range(1,2*L),L))
                j=rng.randrange(2*L,3*L+1)
                y=solve([[t**i for i in idx]+[t**j] for t in x])
                assert all(sum(c*t**i for c,i in zip(y,idx))==t**j for t in x)
                assert all(abs(c)<=L**(j-i) for c,i in zip(y,idx))
                k+=1
    print("sparse exact interpolation cases",k)
if __name__=="__main__":
    lattice();rank();sparse()
