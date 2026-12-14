"""Fixed-size blocks realizing the sharp cutoff for every positive even r.
Coordinates are stored as twice the radius, not as hook lengths.
"""
from itertools import product
from math import prod,factorial as fact,comb
from fractions import Fraction as F
from pathlib import Path
import json

def pol(r):return 33*r**3+174*r**2+338*r+281

def start(r):
    q=r+2;l=2*r+3;k=l+2
    w=(-r*r+57*r+95)%24
    v=next(x for x in product(range(7),repeat=min(4,r)) if sum(a*a for a in x)%24==w)
    H=[]
    for a in v+(0,)*(r-len(v)):
        while a<=sum(H):a+=24
        H.append(a)
    assert sum(H)%2
    X=fact(r)*prod(H)
    b=2**(k*(k-1)//2)
    K=[2**i for i in range(q-1)]
    P=[2**i for i in range(l-1)]
    K.append(fact(l)*prod(P)*24*l*(l+1)*b)
    P.append((2*l*X*fact(q)*prod(K))//(fact(l)*prod(P)))
    assert fact(l)*prod(P)==2*l*X*fact(q)*prod(K)
    def center(S,low):return ((low+1)//2)*2+1+sum(S)
    ck=center(K,0)
    cp=center(P,ck+sum(K))
    def V(S,c):return F(c*c,4)+F(sum(x*x for x in S),12)
    n0=F((r+1)*sum(x*x for x in H)+r**3-56*r*r-140*r+1,24)
    assert n0.denominator==1
    scale=F(prod(P),l*(l+1))
    C=scale*r*(r+1)//2
    D=scale*(comb(q+2,2)*V(K,ck)+r*n0-F(r*pol(r),24)-comb(l+1,2)*V(P,cp))
    assert D.denominator==1 and D%b==C%b==0
    return H,X,K,ck,P,cp,C,int(D),int(n0)

def pattern(steps,center):
    assert center>sum(steps) and (center+sum(steps))%2
    v={center:1}
    for i,s in enumerate(steps):
        assert s>sum(steps[:i])
        v={x+a*s:a*c for x,c in v.items() for a in [-1,1]}
    assert len(v)==2**len(steps)
    return {x for x in v if v[x]>0},{x for x in v if v[x]<0}

def build(r):
    assert r>=2 and r%2==0
    q=r+2;l=2*r+3;k=l+2
    H,X,K,ck,P,cp,C,D,n0=start(r)
    M=2*(cp+sum(P)+sum(H))
    def correction(t,h):
        v=[2**i for i in range(k-1)]
        v.append(abs(t)//prod(v))
        v[-2]*=h;v[-1]*=h
        assert prod(v)==abs(t)*h*h
        return v
    while True:
        n=n0+(r+1)*M*M//2
        blocks=[(K,ck,'swap'),(P,cp,'both'),(H,2*M,'common')]
        end=2*M+sum(H)
        for coeff,h in [(C,M),(D,1)]:
            if coeff:
                S=correction(coeff,h)
                c=end+2+sum(S)
                blocks.append((S,c,'both' if coeff>0 else 'reverse'))
                end=c+sum(S)
        cost=sum(2**(len(s)-1)*c for s,c,_ in blocks)
        pad=n-cost
        if pad>end*3+20:break
        M*=2
    A,B,E,G=set(),set(),set(),set()
    for s,c,mode in blocks:
        u,v=pattern(s,c)
        if mode=='swap':a,b,e,g=v,u,u,v
        if mode=='common':a,b,e,g=u,v,u,v
        if mode=='both':a,b,e,g=v,v,u,u
        if mode=='reverse':a,b,e,g=u,u,v,v
        A.update(a);B.update(b);E.update(e);G.update(g)
    for x in (A,B,E,G):
        if pad%2:x.add(pad)
        else:x.update([end+2,pad-end-2])
    return (A,B),(E,G),n,X

def extend(P,Q,n,X,r):
    q=r+2
    s=2*q*X*(max(map(max,P+Q))+1)
    while True:
        steps=[s*2**i for i in range(q)]
        c=2*sum(steps)+1
        m=fact(q)*prod(steps)//(q*X)
        assert m*q*X==fact(q)*prod(steps)
        pad=m-2**(q-1)*c
        end=c+sum(steps)
        if pad>3*end+20:break
        s*=2
    a,b=pattern(steps,c)
    for t in (a,b):
        if pad%2:t.add(pad)
        else:t.update([end+2,pad-end-2])
    return ((P[0]|a,P[1]|b),(Q[0]|a,Q[1]|b),n+m,X)

def moments(pair,n,k):
    a,b=pair
    assert len(a)==len(b) and sum(a)+sum(b)==2*n
    assert all(x>0 and x%2 for x in a|b)
    return [F(sum(x**i for x in a)-sum((-x)**i for x in b),2**i) for i in range(k+1)]

def verify(r,table):
    q=r+2;l=2*r+3;k=l+2
    w=build(r)
    n0=w[2]
    rounds={2:3,4:2}.get(r,1)
    for t in range(rounds):
        P,Q,n,X=w
        a,b=moments(P,n,k),moments(Q,n,k)
        d=[y-x for x,y in zip(a,b)]
        if not t:saved=d
        assert d==saved
        assert all(a[j]==b[j]==0 for j in range(2,r,2))
        assert a[r]==b[r]==X and d[q] and d[l]==2*l*X*d[q]
        assert all(d[j]==0 for j in range(1,l,2))
        assert (a[q]+b[q])==(2*q*n-F(q*(r**3-56*r*r-140*r+1),12))*X
        y=F(l,k)*d[k]/d[l]-d[q+2]/d[q]
        assert y==r*n0-F(r*pol(r),24)
        if k<=14:
            def obs(u,j):
                return sum(F(c,h)*prod(u[i] for i in v) for v,c,h in table[str(j)])
            for j in range(1,k+1):
                assert obs(b,j)-obs(a,j)==(0 if j<k else -2*r*X*d[q]*(n-n0))
        print(r,t,len(P[0]),len(str(n)),k,'table' if k<=14 else 'moment identities',flush=True)
        if t+1<rounds:w=extend(*w,r)

if __name__=='__main__':
    table=json.loads((Path(__file__).parent/'../uniform-five/through14.json').read_text())
    print('r, extensions, Durfee size, area digits, cutoff, check')
    for r in (2,4,6):verify(r,table)
