"""Exact character check of both layers and finite window endpoints. Stdlib only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import factorial, prod

@cache
def parts(n, h):
    if n == 0: return [()]
    return [(i,)+v for i in range(1,min(n,h)+1) for v in parts(n-i,i)]

# Move one beta number down k steps through unoccupied destination.
@cache
def hooks(lam,k):
    b=[v+len(lam)-i-1 for i,v in enumerate(lam)]
    ans=[]
    for i,x in enumerate(b):
        y=x-k
        if y<0 or y in b: continue
        c=sorted(b[:i]+b[i+1:]+[y],reverse=True)
        sign=(-1)**sum(y<t<x for t in b)
        nu=tuple(v for j,t in enumerate(c) if (v:=t-len(c)+j+1))
        ans.append((nu,sign))
    return ans

@cache
def chi(lam,mu):
    if not mu:return int(not lam)
    return sum(s*chi(nu,mu[1:]) for nu,s in hooks(lam,mu[0]))

def lower(lam):
    # Coefficient at s_lam from adding one box in all possible ways.
    return Q(-sum((a-i)**2 for i,a in enumerate(lam+(0,))
                  if i==0 or lam[i-1]>a),2)

def product(out,P,T,c):
    for v,a in P.items():
        for w,b in T.items():out[tuple(sorted(v+w,reverse=True))]+=a*b*c

def check_layers(limit):
    B=[]; C=[{}]; log=[]; correction=[]; total=0
    for k in range(limit+1):
        top=defaultdict(Q); low=defaultdict(Q)
        ps=parts(k,k)
        weights={v:lower(v) for v in ps}
        for mu in ps:
            z=prod(i**m*factorial(m) for i,m in Counter(mu).items())
            a=b=0
            for v in ps:
                r=chi(v,mu)
                if r:
                    a+=r
                    b+=r*weights[v]
            if a:top[mu]=Q(a,z)
            if b:low[mu]=b/z
            total+=1
        B.append(dict(top)); C.append(dict(low))
        if not k:
            log.append({}); correction.append({})
            continue
        # log top via logarithmic derivative. Correction = C/B.
        top=defaultdict(Q,top); low=defaultdict(Q,C[k])
        for i in range(1,k):
            product(top,log[i],B[k-i],-Q(i,k))
            product(low,correction[i],B[k-i],-1)
        log.append({v:a for v,a in top.items() if a})
        correction.append({v:a for v,a in low.items() if a})
        assert log[k]=={((k,) if k%2 else (k//2,k//2)):Q(1,k)}
        want=defaultdict(Q)
        def add(*v,c=Q(-1)):want[tuple(sorted(v,reverse=True))]+=c
        j=k//2 if k%2 else k//4
        if k%2:
            for i in range(1,j):add(2*i,2*j-2*i)
            if j and j%2==0:add(j,j,c=Q(-1,2))
        else:
            r=k//2-int(k%4==0)
            for i in range(1,j):add(r,2*i,2*j-2*i,c=Q(-1,2))
            for i in range(1,j+int(k%4==2)):add(2*j,2*i,r-2*i)
        got={v:a for v,a in correction[k].items() if any(i%2==0 for i in v)}
        assert got==want,(k,got,want)
    print('character expansion: rows 1..%d, %d cycle types including empty; both layers OK'%(limit,total))

def budgets():
    count=0
    for L in range(2,121):
        for M in range(2*L-1,L*(L+1)//2+1):
            d=2*L; N=2*M+3*L; J=N+2*M-1
            assert N-1-d-(L-1)==2*M
            assert 4*L<=J and N+d-2<=J and N+2*L<=J
            assert N+2*M-1==J and 4*J+2<=8*L**2+20*L-2<=32*L**2+2
            count+=1
    print('index budgets:',count,'cases')
    # In a shorter window, a nonzero alternating sequence can persist for L terms.
    for L in range(1,13):
        xs=[Q(i,L) for i in range(1,L+1)]
        w=[prod((-1-y)/(x-y) for y in xs if x!=y) for x in xs]
        f=lambda j:sum(a*x**j for a,x in zip(w,xs))
        assert all(f(j)==(-1)**j for j in range(L))
        assert f(L)!=(-1)**L
    print('short alternating obstruction: L=1..12 OK')
if __name__=='__main__':
    check_layers(19)
    budgets()
