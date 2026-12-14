"""Evaluate the two sharpness witnesses over Z by triangular interpolation."""
from minors import parts,area,obs
from math import prod
from functools import cache
from itertools import islice
def integer_values(c):
    h=-11*min(c)
    X=sorted(i+11*j for i,q in enumerate(c) for j in range(q-min(c)))
    assert len(X)==h
    # Expand high falling factorials at actual particles in Newton's
    # divided differences and convert to the falling factorial basis.
    v=[prod(range(x-h+1,x+1)) for x in X]
    columns=[]
    for a in range(23):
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
    for n in range(24):
        yield sum(wedge(tuple(i+x for i,x in enumerate((0,)*(h-len(v))+v[::-1]))) for v in parts(n,n))
def witness():
    c=(2,1,2,-4,2,-2,-2,-10,1,2,8)
    d=(4,2,-2,-2,-12,4,2,2,2,2,-2)
    assert area(c,11)==area(d,11)==1148
    assert all(any((i-j)%11 for i,j in zip(c,v)) for v in [d,tuple(-i for i in d[::-1])])
    for a,t in [(c,1),(d,6)]:
        B=list(integer_values(a))
        z=[v%11 for v in B]
        assert z==list(islice(obs(a,11),24))
        assert z==[1,4,1,9,5,4,1,4,4,3,1,9,1,6,7,8,3,6,6,5,4,4,1,t]
        print('Witness',a,'B23 =',B[-1], 'mod 11 =',t)
if __name__=='__main__':witness()
