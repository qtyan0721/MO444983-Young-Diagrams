"""Signed positions in shifted coordinates (positive and negative lists).
Both lists may have repetitions and cancellations. Inputs may be exact
numbers, symbolic expressions or elements of a commutative ring with 1/2.
"""
from fractions import Fraction
from itertools import combinations
from math import prod

def poly(roots):
    a=[1]
    for u in roots:
        a=[v-u*w for v,w in zip([0]+a,a+[0])]
    return a

def sides(pos,neg,half=Fraction(1,2)):
    d=len(pos)
    assert d==len(neg) and d>0
    G,H=(poly([v-half for v in vs]) for vs in (pos,neg))
    return operators(G,H)

def operators(G,H):
    d=len(G)-1
    def left(x):
        return [a-b*x[-1] for a,b in zip([0]+x[:-1],G)]
    def right(x):
        return [-x[i]-x[i+1] for i in range(d-1)]+[
            sum(b*a for b,a in zip(H,x))-x[-1]]
    return ((left,[a-b for a,b in zip(H[:-1],G)]),
            (right,[0]*(d-1)+[1]))

def vectors(A,u,k):
    for i in range(k):
        yield u
        u=[a-i*b for a,b in zip(A(u),u)]

def exterior(A,u,k):
    # State (bit mask, sum of indices) in the exterior algebra.
    states={(0,0):1}
    for i,v in enumerate(vectors(A,u,k)):
        for (mask,s),c in list(states.items()):
            if s+i+mask.bit_count()+1>k:continue
            for j,x in enumerate(v):
                if mask>>j&1:continue
                key=(mask|1<<j,s+i)
                sign=(-1)**((mask>>j).bit_count())
                states[key]=states.get(key,0)+sign*c*x
    return states

def obs(pos,neg,k,half=Fraction(1,2)):
    assert len(pos)==len(neg)
    if not pos:return [1]+[0]*k
    return pair(sides(pos,neg,half),k)

def pair(blocks,k):
    l,r=(exterior(*b,k) for b in blocks)
    out=[0]*(k+1)
    for (mask,s),a in l.items():
        n=mask.bit_count()+s
        for j in range(k+1-n):
            out[n+j]+=a*r.get((mask,j),0)
    return out

def verify_system(A,u,k):
    # Check the paired and diagonal differential equations, coefficientwise.
    v=list(vectors(A,u,k+1))
    def wedge(x,y,i,j):return x[i]*y[j]-x[j]*y[i]
    def S(n,i,j):
        return sum(wedge(v[a],v[n-a],i,j) for a in range((n+1)//2))
    for n in range(k+1):
        for i,j in combinations(range(len(u)),2):
            rhs=-2*S(n,i,j)+wedge(u,v[n],i,j)
            if n:
                for a in range(n//2):
                    x,y=v[a],v[n-1-a]
                    rhs+=wedge(A(x),y,i,j)+wedge(x,A(y),i,j)
                if n%2:
                    x=v[n//2]
                    rhs+=wedge(x,A(x),i,j)
            assert rhs==((n-1)*S(n-1,i,j) if n else 0)
        if n and n%2==0:
            h=n//2
            x=v[h-1]
            b=A(x)
            for i in range(len(u)):
                for j in range(len(u)):
                    assert v[h][i]*v[h][j]==(b[i]*b[j]-
                        (h-1)*(b[i]*x[j]+x[i]*b[j])+(h-1)**2*x[i]*x[j])

def lift(p,e,c,d):
    """Make areas exactly equal while preserving residues modulo p**e."""
    assert p>=3 and p%2 and e>=1 and len(c)==len(d)==p
    assert sum(c)==sum(d)==0
    def area(x):return sum(i*a+p*(a*(a-1)//2) for i,a in enumerate(x))
    Q=p**e
    c,d=list(c),list(d)
    assert (area(c)-area(d))%Q==0
    def diff(i):return 2*i+p*(c[i]+d[i]-c[0]-d[0])
    a,b=diff(1),diff(2)
    step=-3*p*Q if p==3 else p*Q
    z=((1-b)*pow(step,-1,abs(a)))%abs(a)
    drift=[1,1,-2] if p==3 else [0,0,1,-1]
    for i,r in enumerate(drift):c[i]+=r*z*Q
    assert diff(1)==a and diff(2)==b+step*z
    m=(area(d)-area(c))//Q
    v=m
    u=(m-v*diff(2))//a
    for i,t in enumerate([-u-v,u,v]):
        c[i]+=Q*t
        d[i]-=Q*t
    assert area(c)==area(d) and sum(c)==sum(d)==0
    return c,d,area(c)
