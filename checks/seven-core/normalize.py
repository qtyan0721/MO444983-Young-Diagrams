"""Short observations at an odd prime, represented by a zero-sum residue vector and an area tag."""
from verify import area,obs
from itertools import islice
def lift(c,p):
    v=[a%p for a in c[:-1]]
    v.append(-sum(v))
    q,r=divmod((area(c,p)-area(v,p))%(p*p),p)
    assert not r
    v[0]-=p*q
    v[1]+=p*q
    assert sum(v)==0 and all((x-y)%p==0 for x,y in zip(v,c))
    assert (area(c,p)-area(v,p))%(p*p)==0
    return tuple(v)
if __name__=='__main__':
    from random import Random
    rng=Random(444983)
    for p,N in [(3,12),(5,12),(7,6),(11,1)]:
        for _ in range(N):
            v=[rng.randrange(-2,3) for _ in range(p-1)]
            c=tuple(v+[-sum(v)])
            d=lift(c,p)
            assert list(islice(obs(c,p),3*p))==list(islice(obs(d,p),3*p))
        print(p,N,'lift comparisons passed',flush=True)
