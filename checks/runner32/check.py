from functools import cache
from collections import Counter
from math import prod
import sys

def parts(n,m):
    if not n: yield (); return
    for j in range(1,min(n,m)+1):
        for v in parts(n-j,j):yield (j,)+v
@cache
def tab(n):return list(parts(n,n))
@cache
def content(D):
    u=[j-i for i,a in enumerate(D) for j in range(a)]
    return tuple(sum(c**k for c in u) for k in range(7))
@cache
def transpose(D):return tuple(sum(a>j for a in D) for j in range(max(D,default=0)))
@cache
def hook(D):
    T=transpose(D)
    return prod(a-j+T[j]-i-1 for i,a in enumerate(D) for j in range(a))
def K(A,B):
    x=Counter(j-i for D in (A,B) for i,a in enumerate(D) for j in range(a))
    u=Counter(j-i for i,a in enumerate(A) for j in range(a))
    v=Counter(j-i for i,a in enumerate(B) for j in range(a))
    for i,h in u.items():
        for j,k in v.items():
            x[i+j+1]+=h*k;x[i+j-1]+=h*k;x[i+j]-=2*h*k
    assert min(x.values(),default=0)>=0
    return tuple(sorted(x.elements()))
def H(A,B,t):return hook(A)*hook(B)*abs(prod(t+2*k for k in K(A,B)))
def b7(A,B,t):
    a,b=content(A),content(B)
    x=(a[0]-b[0])*t+4*(a[1]-b[1])
    # For differences only: the common leading term w*t^6 is suppressed.
    r=24*(a[1]+b[1])*t**5+240*(a[2]+b[2])*t**4+1280*(a[3]+b[3])*t**3+3840*(a[4]+b[4])*t*t+6144*(a[5]+b[5])*t+4096*(a[6]+b[6])
    z=(a[0]-b[0])*t**3+12*(a[1]-b[1])*t*t+48*(a[2]-b[2])*t+64*(a[3]-b[3])
    return r-128*x*z

def load():
    for line in open(sys.argv[1]):
        w,t,a,i,j,c,k,l=map(int,line.split())
        yield w,t,tab(a)[i],tab(w-a)[j],tab(c)[k],tab(w-c)[l]
from math import isqrt,factorial
def roots(a,b,c):
    if a==0:
        if b==0:return [] if c else None
        return [] if c%b else [-c//b]
    d=b*b-4*a*c
    if d<0:return []
    x=isqrt(d)
    if x*x!=d:return []
    return list(set(t//(2*a) for t in (-b-x,-b+x) if t%(2*a)==0))
def direct(A,B,t):
    w=sum(A)+sum(B); l=(t-1)//2
    beads=sorted(2*(r-1-i+(d[i] if i<len(d) else 0))+a for a,r,d in ((1,w+l,A),(0,w,transpose(B))) for i in range(r))
    return tuple(x-i for i,x in reversed(list(enumerate(beads))) if x>i)
def verify(A,B,t):
    h=H(A,B,t)
    w=sum(A)+sum(B);l=(t-1)//2
    D=direct(A,B,t)
    assert l<180
    assert sum(D)==l*(l+1)//2+2*w
    assert hook(D)==hook(tuple(range(l,0,-1)))*h*2**w
    return h
def main():
    stat=Counter()
    for w,t,A,B,C,D in load():
        stat['all']+=1
        if t:
            if b7(A,B,t)!=b7(C,D,t):continue
            stat['fixed b7']+=1
            pos=[t]
        else:
            stat['moving']+=1
            a,b,c,d=map(content,(A,B,C,D))
            assert all(a[i]+b[i]==c[i]+d[i] for i in range(5))
            assert all(a[i]-b[i]==c[i]-d[i] for i in range(2))
            def g(x):return b7(A,B,x)-b7(C,D,x)
            q=g(0);s=(g(1)-g(-1))//2;r=g(1)-s-q
            assert g(3)==9*r+3*s+q
            pos=roots(r,s,q)
            if pos is None:
                stat['polynomial b7']+=1
                print('identity',w,A,B,C,D,flush=True)
                continue
            pos=[x for x in pos if x>0 and x%2]
            stat['moving b7']+=len(pos)
        for x in pos:
            assert b7(A,B,x)==b7(C,D,x)
            print(w,x,A,B,C,D,file=archive)
            stat['max shift']=max(stat['max shift'],x)
            if verify(A,B,x)==verify(C,D,x):
                print('survivor',w,x,A,B,C,D,flush=True)
                stat['same H']+=1
    print(stat)
    assert not stat['polynomial b7'] and not stat['same H']
if __name__=='__main__':
    with open('last.txt','w') as archive:main()
