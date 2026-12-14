from rank import *
from random import Random
from functools import cache
from math import factorial
from pathlib import Path
import json

def partitions(n,h):
    if not n:yield ()
    for v in range(1,min(n,h)+1):
        for w in partitions(n-v,v):yield (v,)+w

@cache
def paths(lam):
    if not lam:return (1,)
    t=[1]+[0]*sum(lam)
    for i,v in enumerate(lam):
        if i+1<len(lam) and v==lam[i+1]:continue
        q=lam[:i]+((v-1,) if v>1 else ())+lam[i+1:]
        for j,u in enumerate(paths(q)):t[j+1]+=u
    return tuple(t)

h=Fraction(1,2)
cnt=0
for n in range(17):
    for w in partitions(n,n):
        x=[a-i-h for i,a in enumerate(w) if a>i]
        y=[i+h-sum(a>i for a in w) for i in range(len(x))]
        g=paths(w)
        assert obs(x,y,n+2)==[Fraction(factorial(n)*g[n-j],factorial(n-j)*g[n]) for j in range(n+1)]+[0,0]
        cnt+=1
print('corner recursion',cnt)
rng=Random(444983)
table=json.loads((Path(__file__).parent/'../uniform-five/through14.json').read_text())
for d in range(1,11):
    for rep in range(4):
        x,y=([rng.randint(-3,4)+h for i in range(d)] for _ in range(2))
        P=[sum(a**j-b**j for a,b in zip(x,y)) for j in range(15)]
        w=obs(x,y,14)
        assert w==[1]+[sum(Fraction(a,b)*prod(P[j] for j in z)
            for z,a,b in table[str(i)]) for i in range(1,15)]
        for side in sides(x,y):verify_system(*side,16)
print('signed tests 40 through 14, differential equations 80 through 16')
cnt=0
for p in (3,5,7,11,19):
    for e in (1,2,3):
        Q=p**e
        for _ in range(40):
            def rand():
                v=[rng.randrange(-Q,Q) for _ in range(p-1)]
                return [-sum(v)]+v
            c,d=rand(),rand()
            def area(x):return sum(i*v+p*v*(v-1)//2 for i,v in enumerate(x))
            for i in range(e):
                z=(area(c)-area(d))%p**(i+1)
                d[1]+=z
                d[0]-=z
            a,b,m=lift(p,e,c,d)
            assert all((u-v)%Q==0 for u,v in zip(a+b,c+d))
            assert area(a)==area(b)==m
            cnt+=1
print('area lifts',cnt)
# The even-weight root-of-unity examples, checked by the independent rank formula.
for w,p,g in [(2,5,2),(4,13,2),(6,19,2),(8,41,6),(10,31,3),(12,37,2)]:
    x=[pow(g,i*((p-1)//w),p) for i in range(w)]
    assert len(set(x))==w
    z=obs(x,[0]*w,2*w,(p+1)//2)
    assert all(b%p==0 for b in z[1:-1]) and z[-1]%p!=0
    print('weight',w,'prime',p,'first change',2*w,'value',z[-1]%p)
from sieve import key
cnt=0
for p in (3,5,7,11):
    for d in range(1,7):
        for rep in range(4):
            a,b=([rng.randrange(p) for _ in range(d)] for _ in range(2))
            c=[a.count(i)-b.count(i) for i in range(p)]
            # Unshifted roots in the abacus comparison equal the runner numbers.
            lhs=obs([x+h for x in a],[x+h for x in b],11)
            assert key(c,p,11)==tuple(int(x)%p for x in lhs)
            cnt+=1
print('Laurent recurrence against rank formula',cnt)
# The exceptional prime from the previous total-four paper.
a,b=[tuple(u%751 for u in obs(x,y,11,376)) for x,y in
     [([610],[278]),([42,488,694],[19,274,599])]]
assert a[:-1]==b[:-1] and (a[-1],b[-1])==(647,201)
print('previous exceptional prime 751',a[-1],b[-1])
