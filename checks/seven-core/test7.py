from collide import *
from math import factorial,prod
def shape(c):
    p=len(c); R=-min(c)
    xs=sorted(p*j+i for i,a in enumerate(c) for j in range(R+a))
    return tuple(reversed([x-i for i,x in enumerate(xs) if x>i]))
@lru_cache(None)
def g(w):
    if not w:return (1,)
    children=[w[:i]+((x-1,) if x>1 else ())+w[i+1:] for i,x in enumerate(w) if i+1==len(w) or w[i+1]<x]
    return (1,)+tuple(map(sum,zip(*(g(v) for v in children))))
def B(w,k):
    n=sum(w)
    q,r=divmod(prod(range(n-k+1,n+1))*g(w)[n-k],g(w)[n])
    assert not r
    return q
def direct(c,p):
    w=shape(c)
    return tuple(B(w,k) for k in range(p+1))
if __name__=='__main__':
    for n,c,d,i,j,U,V,h in sorted(pairs(7,32)):
        b=direct(c,7);a=direct(d,7)
        if n==24: print(n,c,d,shape(c),shape(d),b,a,(b[7]-a[7])%7,(U*V+h)%7)
        assert all((x-y)%7==0 for x,y in zip(a[:7],b[:7]))
        assert (b[7]-a[7])%7==(U*V+h)%7!=0
    print('ok',g.cache_info())
