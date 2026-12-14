from minors import *
from collections import Counter
def tag(c,t):
    k=((t-area(c,13))%169)//13
    if k>6:k-=13
    d=list(c);d[0]-=13*k;d[1]+=13*k
    assert area(d,13)%169==t
    return tuple(d)
def charge(m):
 c=[-sum(pow(k,12-i,13)*r for i,r in enumerate(m,1))%13 for k in range(-6,7)]
 c=[(i+6)%13-6 for i in c]
 c[6]-=sum(c)
 assert all(sum(k**i*b for k,b in zip(range(-6,7),c))%13==r for i,r in enumerate(m,1))
 return tuple(c)
def check(pairs):
 hist=Counter()
 for i,(a,b) in enumerate(pairs):
    assert area(a,13)%13==area(b,13)%13
    for t in range(area(a,13)%13,169,13):
        c,d=tag(a,t),tag(b,t)
        f,g=obs(c,13),obs(d,13)
        for k in range(32):
            if next(f)!=next(g):break
        else:raise AssertionError((a,b,t))
        assert k>=25
        if not hist[k]:print('example',i,t,k,a,b,flush=True)
        hist[k]+=1
    print(i,hist,flush=True)
 assert hist=={25:962,26:26}
