from early import states
from recover import *
from itertools import combinations
from collections import defaultdict
p=19
y=B(charge([0,0,1,0,1,0,4]+[0]*12),0,36)
C=states(p,0,(y,0))
assert len(C)==38 and len(set(tuple(m) for m in C))==38
def base(m):
 a=[(t+9)%19-9 for t in charge(m)]
 while sum(a)>0:a[a.index(max(a))]-=19
 while sum(a)<0:a[a.index(min(a))]+=19
 return a
def opts(m):
 a=base(m)
 n=area(a,p)
 assert n%p==0
 out={}
 for k in (1,2,3):
    by=defaultdict(list)
    for t in combinations(range(p),k):by[sum(t)%p].append(t)
    for r in range(p):
        for u in by[r]:
            for v in by[(r+n//p)%p]:
                if any(i in v for i in u):continue
                N=n+19*(sum(u)-sum(v))+361*(sum(a[i] for i in u)-sum(a[i] for i in v)+19*k)
                if N not in out:
                    b=a[:]
                    for i in u:b[i]+=19
                    for i in v:b[i]-=19
                    assert N==area(b,p) and N%361==0
                    out[N]=b
 return out
D=[opts(m) for m in C]
N=min(set.intersection(*(set(o) for o in D)))
print(N)
with open('charges.txt','w') as f:
 for m,o in zip(C,D):
    c=o[N]
    Y=B(c,N,36)
    assert moments(c,p)==m and y[:20]==Y[:20] and y[21]==Y[21]
    print(*c,file=f)
