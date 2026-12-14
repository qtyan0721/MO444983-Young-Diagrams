"""Independent finite checks using reduction by the actual particle polynomial.
No tables of shifted symmetric polynomials are used.
"""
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
def area(v,p):
    assert sum(v)==0 and len(v)==p
    return p*sum(i*i for i in v)//2+sum(i*x for i,x in enumerate(v))
