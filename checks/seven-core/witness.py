from test7 import B,shape,g
from verify import obs,area,moment
from itertools import islice
p=11
c=(-1,-2,1,1,0,0,1,0,0,0,0)
d=(-1,1,1,-1,1,1,0,1,0,-1,-2)
v=(1,0,-1,0,0,0,0,0,0,0,0)
for a in (c,d):
    w=shape(a)
    print(w,sum(w),flush=True)
    b=[B(w,k) for k in range(13)]
    print(b,flush=True)
    print([x%11 for x in b],g.cache_info(),flush=True)
    assert [x%11 for x in b]==list(islice(obs(a,11),13))
    print([moment(a,k,11)%11 for k in range(1,11)])
    for t in (1,2):
        z=tuple(x+121*t*y for x,y in zip(a,v))
        print(t,area(z,11))
        assert area(z,11)==53+11*121**2*t*t-24*121*t
common=[1,9,6,1,2,0,7,2,0,2,4,6]
for a,end in [(c,9),(d,2)]:
    assert [B(shape(a),k)%p for k in range(13)]==common+[end]
    assert sum(x*y for x,y in zip(a,v))==-2
print('PASS')
