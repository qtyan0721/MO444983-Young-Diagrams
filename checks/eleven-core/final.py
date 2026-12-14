from minors import obs,area
from collections import Counter
def to_tag(c,t):
    k=((t-area(c,11))%121)//11
    if k>5:k-=11
    d=list(c);d[0]-=11*k;d[1]+=11*k
    assert area(d,11)%121==t
    return tuple(d)
def check(pairs):
    hist=Counter()
    for a,b in pairs:
        assert area(a,11)%11==area(b,11)%11
        for t in range(area(a,11)%11,121,11):
            c,d=to_tag(a,t),to_tag(b,t)
            f,g=obs(c,11),obs(d,11)
            for k in range(24):
                if next(f)!=next(g):break
            else:raise AssertionError((a,b,t))
            hist[k]+=1
    assert hist=={21:297,23:11}
    print('Tagged comparisons:',hist)
