from verify import *
from test7 import B
p=11
groups=defaultdict(list)
for n,c in charges(p,65):
    if c<=tuple(-x for x in c[::-1]):
        groups[n,moment(c,3,p)%p,moment(c,5,p)%p,moment(c,2,p)**2%p].append(c)
print('cores',sum(map(len,groups.values())),flush=True)
best=6
T=Counter()
for key,G in sorted(groups.items()):
    n=key[0]
    for c,d in combinations(G,2):
        sub=[x-y for x,y in zip(c,d)]
        add=[-x-y for x,y in zip(c,d)]
        i,U=index(sub,p);j,V=index(add,p)
        if not i or not j or i==j or i+j+1>=p:continue
        H=next((r for r in (7,9) if moment(sub,r,p)%p),0)
        if H!=i+j+1:continue
        a=moment(sub,H,p)*pow(H,-1,p)%p
        if (a+U*V)%p:continue
        f,g=obs(c,p),obs(d,p)
        for k in range(n+1):
            x,y=next(f),next(g)
            if x!=y:break
        assert k>H and x!=y
        T[H,k]+=1
        if k>best or T[H,k]==1:
            best=max(k,best)
            w,z=shape(c),shape(d)
            print(n,H,k,c,d,w,z,'i,j,U,V,a,x,y',i,j,U,V,a,x,y,flush=True)
            if n<46:
                for v in [w,z]:print([B(v,t)%p for t in range(k+1)],flush=True)
print(T)
