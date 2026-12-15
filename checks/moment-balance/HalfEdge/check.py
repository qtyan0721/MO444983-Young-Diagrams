"""Exact tests of the finite-row inputs. Run from any directory with Python 3."""
from fractions import Fraction as F
from collections import defaultdict
from pathlib import Path
from functools import lru_cache
import json
data=json.loads(Path(__file__).with_name("through14.json").read_text())
b=[{():F(1)}]+[{tuple(sorted(m)):F(c,d) for m,c,d in data[str(k)]} for k in range(1,15)]
log=[{}]
for k in range(1,15):
    row=defaultdict(F,b[k])
    for i in range(1,k):
        for m,x in log[i].items():
            for n,y in b[k-i].items():
                row[tuple(sorted(m+n))]-=F(i,k)*x*y
    log.append({m:v for m,v in row.items() if v})
    for m,v in log[k].items():
        assert sum(m)<=k and len(m)<=k-sum(m)+2
        assert sum(i%2==0 for i in m)%2==0
        if sum(m)==k-2 and len(m)==4 and m[:2]==(1,1) and m[2]%2==0:
            assert m[3]-m[2]<=4
            print("loss 2",k,m,v)
    assert {m:v for m,v in log[k].items() if sum(m)==k}=={((k,) if k%2 else (k//2,k//2)):F(1,k)}
    cubic=defaultdict(F)
    for a in range(1,k):
        for c in range(1,k):
            for z in [a+c-1,a+c+1]:
                if a+c+z==k-1:
                    cubic[tuple(sorted((a,c,z)))]-=F(1,2)
    assert {m:v for m,v in log[k].items() if sum(m)==k-1 and len(m)==3}==cubic
    if k%2:
        j=k//2
        expected=defaultdict(F)
        for i in range(1,j):
            expected[tuple(sorted((2*i,2*j-2*i)))]-=1
        if j and j%2==0:
            expected[(j,j)]-=F(1,2)
        assert {m:v for m,v in log[k].items() if sum(m)==k-1 and any(i%2==0 for i in m)}==expected
assert log[10][(1,1,2,4)]==F(19,2)
# independent quartic calculation from the differential operator, with ordered sums
D=defaultdict(F)
def add(m,c):
    if sum(m)<=12:
        D[tuple(sorted(m))]+=c
for a in range(1,13):
    for c in range(1,13):
        for e in range(1,13):
            add((a,c,e,a+c+e+2),F(1,12))
            add((a,c,e,a+c+e-2),F(1,12))
        for i in range(1,a+c+2):
            add((a,c,i,a+c+2-i),F(1,8))
        for z in (a+c-1,a+c+1):
            trip=(a,c,z)
            for idx,r in enumerate(trip):
                rem=trip[:idx]+trip[idx+1:]
                for i in range(1,r-1):
                    add(rem+(i,r-1-i),F(r,8))
                for i in range(1,14):
                    add(rem+(i,i+r-1),F(r,4))
assert D=={m:v for k in range(1,15) for m,v in log[k].items() if len(m)==4 and sum(m)==k-2}
@lru_cache(None)
def g(lam):
    if not lam:
        return (1,)
    out=[1]+[0]*sum(lam)
    for i,v in enumerate(lam):
        if i+1==len(lam) or v>lam[i+1]:
            child=lam[:i]+((v-1,) if v>1 else ())+lam[i+1:]
            for j,x in enumerate(g(child)):
                out[j+1]+=x
    return tuple(out)
def partitions(n,w):
    if n==0:
        yield ()
    for i in range(1,min(n,w)+1):
        for tail in partitions(n-i,i):
            yield (i,)+tail
def product(items):
    out=1
    for t in items:
        out*=t
    return out
cnt=0
for n in range(1,15):
    for lam in partitions(n,n):
        X=[F(a-i,1)-F(1,2) for i,a in enumerate(lam)]
        Y=[-F(2*i+1,2) for i in range(len(lam))]
        U=[sum(x**j for x in X)-sum(y**j for y in Y) for j in range(15)]
        obs=g(lam)
        falling=1
        for j in range(1,15):
            falling*=n+1-j
            value=sum(c*product(U[r] for r in m) for m,c in b[j].items())
            assert value==(F(falling*obs[n-j],obs[-1]) if j<=n else 0)
            cnt+=1
print("exact comparison of B with deletion counts:",cnt)
print("all checks passed")
