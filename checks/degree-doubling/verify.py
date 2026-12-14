from recover import *
from test import obs,islice
from collections import Counter
G=[tuple(map(int,r.split())) for r in open('charges.txt')]
def key(c):return min(tuple(v%19 for v in c),tuple(-v%19 for v in c[::-1]))
assert len(G)==len(set(map(key,G)))==38
counts=Counter()
for c in G:
    assert len(c)==19 and sum(c)==0 and area(c,19)==10108
    assert moments(c,19)[2]==1
    y=tuple(islice(obs(c,19),24))
    assert y==tuple(B(c,10108,23))
    counts[y]+=1
assert len({a[:20]+(a[21],) for a in counts})==1
print('At 19, omitting index 20:',len(G),'orbits at area 10108')
for k in (20,21,22,23):
    d=Counter()
    for a,t in counts.items():d[a[:k+1]]+=t
    assert max(d.values())=={20:4,21:4,22:2,23:1}[k]
    print('Up to index',k,'largest residual class',max(d.values()))
