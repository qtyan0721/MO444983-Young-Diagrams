"""Independent batch computation via division by X in the falling-factorial basis.
No precomputed table. All base residue vectors are included, both orientations."""
import numpy as np
from itertools import permutations
from math import prod
def parts(k,m):
    if not k:yield ();return
    for a in range(1,min(m,k)+1):
        for tail in parts(k-a,a):yield (a,)+tail

def block(ids,p,n):
    # charge c_r, 1<=r<p, first digits and one higher digit on runner 1.
    digits=np.array([(ids//p**i%p).astype(np.int32) for i in range(p)])
    a=digits[:-1].copy()
    a[0]+=p*digits[-1]
    c=np.vstack((-a.sum(axis=0),a))
    areas=((np.arange(p)@c)+p*(c*c).sum(axis=0)//2)%(p*p)
    canon=np.minimum(ids%(p**(p-1)),(p**np.arange(p-1))@((-c[-2::-1])%p))
    # P=f_h, h sufficiently large, divisible by p. Each transfer from
    # residue 0 to r updates P by -r*(P/X).
    d=np.zeros((n+1,len(ids)),dtype=np.int32)
    d[0]=1
    for r in range(1,p):
        for count in range(int(a[r-1].max())):
            take=a[r-1]>count
            y=0
            for j in range(1,n+1):
                y=(d[j-1]+(j-1)*y)%p
                if j>1:d[j-1]=(d[j-1]-last)%p
                last=r*take*y
            d[n]=(d[n]-last)%p
    # remainder columns of index h through h+n-1, indexed by distance below h
    M=[(-d[1:])%p]
    for j in range(1,n):
        old=M[-1]
        M.append((old[1:]-np.arange(j,n,dtype=np.int32)[:,None]*old[:-1]+M[0][:n-j]*old[0])%p)
    key=areas.copy()
    for k in range(1,n+1):
        total=np.zeros(len(ids),dtype=np.int32)
        for lam in parts(k,k):
            l=len(lam)
            pos=[i+lam[l-1-i] for i in range(l)]
            kept=[v for v in pos if v<l]
            miss=[l-1-j for j in range(l) if j not in kept]
            high=[v-l for v in pos if v>=l]
            assert len(high)==len(miss)<=3
            sg=(-1)**sum(v-i for i,v in enumerate(kept))
            for perm in permutations(high):
                sign=sg*(-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
                total+=sign*prod(M[x][y] for x,y in zip(perm,miss))
        if k==n: previous=key.copy()
        key=key*p+total%p
    return key,canon,previous

def run(p,n):
    a=np.arange(p**p,dtype=np.int64)
    key,canon,prev=[np.concatenate(x) for x in zip(*(block(ids,p,n) for ids in np.array_split(a,max(1,len(a)//15000))))]
    t=key.argsort()
    equal=key[t][1:]==key[t][:-1]
    assert np.all(canon[t][1:][equal]==canon[t][:-1][equal])
    print('p,degree,raw states,distinct keys,charge orbits',p,n,len(a),len(a)-equal.sum(),len(set(canon)))
    t=prev.argsort()
    print('previous degree collisions of different classes',int(((prev[t][1:]==prev[t][:-1])&(canon[t][1:]!=canon[t][:-1])).sum()))
if __name__=='__main__':
    for p,n in [(3,4),(5,8),(7,12)]:run(p,n)
