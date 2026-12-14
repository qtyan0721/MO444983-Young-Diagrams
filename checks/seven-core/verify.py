"""Independent finite checks using reduction by the actual particle polynomial.
No tables of shifted symmetric polynomials are used.
"""
from collide import *
from test7 import shape,direct
from itertools import groupby
from functools import cache
@cache
def parts(n,m):
    if n==0:return [()]
    return [(i,)+s for i in range(1,min(n,m)+1) for s in parts(n-i,i)]
@cache
def specs(n,h):
    ans=[]
    for lam in parts(n,n):
        l=len(lam)
        if l>h:continue
        tail=[h-i-1+x for i,x in enumerate(lam)][::-1]
        rows=[r for r in range(h-l,h) if r not in tail]
        cols=[t-h for t in tail if t>=h]
        sign=(-1)**sum(r<t<h for r in rows for t in tail)
        ans.append((rows,cols,sign))
    return ans
def det(a):
    if not a:return 1
    if len(a)==1:return a[0][0]
    if len(a)==2:return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((-1)**i*t*det([r[:i]+r[i+1:] for r in a[1:]]) for i,t in enumerate(a[0]) if t)
def obs(c,p):
    # express prod(X-r)^m_r directly in falling factorials
    poly=[1]
    for r,v in enumerate(c):
        for _ in range(v-min(c)):
            poly=[((j-r)*a+b)%p for j,(a,b) in enumerate(zip(poly+[0],[0]+poly))]
    h=len(poly)-1
    assert poly[-1]==1
    v=[-x%p for x in poly[:-1]]
    yield 1
    cols=[]
    while True:
        cols.append(v)
        ans=0
        for row,col,s in specs(len(cols),h):
            ans+=s*det([[cols[i][j] for j in row] for i in col])
        yield ans%p
        v=[((j-h-len(cols)+1)*a+b+v[-1]*t)%p for j,(a,b,t) in enumerate(zip(v,[0]+v,cols[0]))]
def classify(c,d,p):
    # oriented as B(c)-B(d)
    def lead(w,even):
        if not any(w):return (10**9,0,0)
        L=1
        while all(x%p==0 for x in w):
            L*=p;w=[x//p for x in w]
        k=next(k for k in range(1,p) if moment(w,k,p)%p)
        assert k%2==int(not even)
        alpha=moment(w,k,p)*pow(2*k,-1,p)%p
        if not even:return k*L,alpha,0
        return (k+1)*L-1,alpha if L==1 else -k*alpha, -k if L==1 else 1
    sub=[x-y for x,y in zip(c,d)]
    add=[-x-y for x,y in zip(c,d)]
    H,a,_=lead([x-y for x,y in zip(sub,sub[::-1])],False)
    i,u,s=lead([x+y for x,y in zip(sub,sub[::-1])],True)
    j,v,t=lead([x+y for x,y in zip(add,add[::-1])],True)
    K=i+j+(i!=j)
    b=-u*v*(i if i==j else s*j+t*i)*pow(2,-1,p)
    if H==K:assert H==p and (2*a+b)%p==0
    return min(H,K),((a if H<=K else 0)+(b if K<=H else 0))%p
def run(p,N):
    strata=defaultdict(list)
    for n,c in charges(p,N):
        if c<=tuple(-x for x in c[::-1]):
            assert n==area(c,p)
            strata[n].append(c)
    count=Counter()
    for n,G in sorted(strata.items()):
        pending=[G]
        scans={c:obs(c,p) for c in G}
        for k in range(n+1):
            pending1=[]
            for group in pending:
                values=defaultdict(list)
                for c in group:values[next(scans[c])].append(c)
                for z in values.values():
                    if len(z)>1:pending1.append(z)
                for x,y in combinations(values,2):
                    count[k]+=len(values[x])*len(values[y])
                    # test leading coefficient on representatives of each split
                    c,d=values[x][0],values[y][0]
                    assert classify(c,d,p)==(k,(x-y)%p),(k,c,d,x,y,classify(c,d,p))
            pending=pending1
            if not pending:break
        assert not pending
    print('p',p,'area<=',N,'cores',sum(map(len,strata.values())),'pairs',sum(count.values()),'first indices',sorted(count.items()),flush=True)
    cases=Counter()
    for n,c,d,i,j,U,V,h in pairs(p,N):
        f=obs(c,p);g=obs(d,p)
        assert all(next(f)==next(g) for _ in range(p))
        x,y=next(f),next(g)
        assert (x-y)%p==(h+U*V)%p!=0
        cases[i,j]+=1
    print('all degree-p ties checked',cases,flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]),int(sys.argv[2]))
