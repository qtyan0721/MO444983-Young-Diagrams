from verify import *
def check(c,d,p):
    k,w=classify(c,d,p)
    assert area(c,p)==area(d,p)
    l=obs(c,p);r=obs(d,p)
    for i in range(k):
        assert next(l)==next(r),i
    a,b=next(l),next(r)
    assert (a-b)%p==w!=0
    print('area',area(c,p),'p',p,'degree',k,'difference',w)
for x,y in [((1,-1,0,0,0,-1,1),(0,0,1,-2,1,0,0)),((1,0,-1,0,-1,0,1),(0,1,0,-2,0,1,0))]:
    c=tuple(7*t+u for t,u in zip(x,y));d=tuple(-7*t+u for t,u in zip(x,y))
    check(c,d,7)
