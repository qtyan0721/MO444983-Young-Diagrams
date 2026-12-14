"""Evaluate the two sharpness witnesses over Z by triangular interpolation."""
from minors import parts,area,obs
from math import prod
from functools import cache
from itertools import islice
def integer_values(c,K):
    h=-13*min(c)
    X=sorted(i+13*j for i,q in enumerate(c) for j in range(q-min(c)))
    assert len(X)==h
    # Expand high falling factorials at actual particles in Newton's
    # divided differences and convert to the falling factorial basis.
    v=[prod(range(x-h+1,x+1)) for x in X]
    columns=[]
    for a in range(K):
        level=v[:];coeff=[level[0]]
        for r in range(1,h):
            u=[]
            for i in range(len(level)-1):
                q,rem=divmod(level[i+1]-level[i],X[i+r]-X[i])
                assert not rem
                u.append(q)
            level=u
            coeff.append(u[0])
        row=[coeff[-1]]
        for b in range(h-2,-1,-1):
            row=[(i-X[b])*y+x for i,(x,y) in enumerate(zip([0]+row,row+[0]))]
            row[0]+=coeff[b]
        columns.append(row)
        v=[u*(x-h-a) for u,x in zip(v,X)]
    @cache
    def wedge(cols):
        if not cols:return 1
        t=cols[-1]
        if t<h:return int(t==len(cols)-1)
        start=next(i for i,v in enumerate(cols) if v!=i)
        # Use a Laplace expansion along all missing unit rows.
        holes=tuple(i for i in range(start,h) if i not in cols)
        high=tuple(i-h for i in cols if i>=h)
        return (-1)**sum(h-1-i-j for j,i in enumerate(reversed(holes)))*minor(holes,high)
    @cache
    def minor(rows,cols):
        if not rows:return 1
        return sum((-1)**j*columns[k][rows[0]]*minor(rows[1:],cols[:j]+cols[j+1:]) for j,k in enumerate(cols))
    for n in range(K+1):
        yield sum(wedge(tuple(i+x for i,x in enumerate((0,)*(h-len(v))+v[::-1]))) for v in parts(n,n))
import ast,sys
from itertools import combinations
def sizes(c):
 out={}
 for r in range(5):
    for pos in combinations(range(13),r):
        for neg in combinations([i for i in range(13) if i not in pos],r):
            v=tuple(k+13*((i in pos)-(i in neg)) for i,k in enumerate(c))
            out[area(v,13)]=v
 return out
i,K=map(int,sys.argv[1:])
a,b=ast.literal_eval(open('pairs').read())[i]
s,t=sizes(a),sizes(b)
m=min(s.keys()&t.keys())
print(i,K,m,s[m],t[m],flush=True)
assert all(any((x-y)%13 for x,y in zip(a,v)) for v in (b,[-u for u in b[::-1]]))
def vals(v):
 z=[x%13 for x in integer_values(v,K)]
 print(z,flush=True)
 assert z==list(islice(obs(v,13),K+1))
 return z
A,B=vals(s[m]),vals(t[m])
assert A[:-1]==B[:-1] and A[-1]!=B[-1]
