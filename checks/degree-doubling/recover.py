from test import B,area,Random
from functools import cache
def moments(c,p):
 return [sum(pow(s,j,p)*a for s,a in enumerate(c,-p//2+1))%p for j in range(p)]
@cache
def powers(p):
 return [[-pow(s,p-1-j,p)%p for j in range(1,p)] for s in range(-(p//2),p//2+1)]
def charge(M):
 p=len(M)
 return tuple(sum(a*b for a,b in zip(row,M[1:]))%p for row in powers(p))
def canonical(M):
 i=next((i for i in range(2,len(M),2) if M[i]),None)
 if i and M[i]>len(M)//2:
    M=M[:];M[::2]=[(-a)%len(M) for a in M[::2]]
 return M
def recover(p,tag,Y,verbose=False):
 # assumes valid input; return representatives for the first digit up to transposition
 K=2*p-2
 assert len(Y)>=K+1 and tag%p==Y[1]
 def probe(M,k):
    return B(charge(M),tag,k)
 M=[0]*p;M[1]=Y[1]
 r=None
 for k in range(3,K+1):
    if k%2 and k<p:
        M[k]=(k*(Y[k]-probe(M,k)[k]))%p
    if k%4==0:
        d=(k*(Y[k]-probe(M,k)[k]))%p
        if d:
            r=k//2
            M[r]=next(t for t in range(1,p//2+1) if t*t%p==d)
            break
 if not r:
    assert probe(M,K)==Y[:K+1]
    return [M]
 if 2*r+1<p:M[2*r+1]=((2*r+1)*(Y[2*r+1]-probe(M,2*r+1)[-1]))%p
 states=[M]
 for q in range(r+2,p,2):
    H=r+q+1
    nxt=[]
    for m in states:
        X=m[r]
        if H>=p:
            # all odd moments already determined
            delta=Y[H]-probe(m,H)[H]
            m[q]=(delta*pow((-1 if H==p else -2)*X,-1,p))%p
            if probe(m,H)==Y[:H+1]:nxt.append(m)
            continue
        A=probe(m,H+1)
        def branch(t):
            a=m[:];a[q]=t
            a[H]=H*(Y[H]-A[H]+2*X*t)%p
            return a
        if q==r+2:
            vals=range(p)
        else:
            C=(-r*(4*q+r+4)*X*pow(2,-1,p))%p
            a0=probe(branch(0),H+1)
            if C:vals=[(Y[H+1]-a0[-1])*pow(C,-1,p)%p]
            elif a0[-1]==Y[H+1]:vals=range(p)
            else:vals=[]
        for t in vals:
            a=branch(t)
            if probe(a,H+1)==Y[:H+2]:nxt.append(a)
    states=nxt
    if verbose:print('r,q,H,count',r,q,H,len(states),flush=True)
    assert 1<=len(states)<=2*p,(r,q)
 return [a for a in states if probe(a,K)==Y[:K+1]]
if __name__=='__main__':
 rng=Random(13444983)
 for p in (3,5,7,11,13,17,19,23,29,31,37):
    ct=0;high=0
    for r in range(2,p+2,2):
        M=[0]+[rng.randrange(p) if i%2 or i>=r else 0 for i in range(1,p)]
        if r<p:M[r]=rng.randint(1,p//2)
        c=list(charge(M));c[0]-=sum(c)
        tag=area(c,p)
        Y=B(c,tag,2*p-2)
        cand=recover(p,tag,Y,verbose=p==19 and r==2)
        assert M in cand,(p,r,M,cand)
        high=max(high,len(cand));ct+=1
    print('p, branches sampled, max list',p,ct,high,flush=True)
