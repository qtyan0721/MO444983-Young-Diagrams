"""Exact regression tests for the interpolation and separation identities.
No numerical tolerance or floating-point root finder is used.
"""
from fractions import Fraction as Q
from collections import defaultdict
import random
import sympy as S

def interpolate(data):
    # first divided differences include the derivative at a repeated node
    xs=[x for x in sorted(data) for _ in range(2)]
    row=[data[x][0] for x in xs]
    coeff=[row[0]]
    for k in range(1,len(xs)):
        row=[data[x][1] if xs[i+k]==x else
             (row[i+1]-row[i])/(xs[i+k]-x)
             for i,x in enumerate(xs[:-k])]
        coeff.append(row[0])
    out=[coeff[-1]]
    for x,c in reversed(list(zip(xs[:-1],coeff[:-1]))):
        out=[u-x*v for u,v in zip([c]+out,out+[0])]
    return out

def value(f,x):
    v=d=Q(0)
    for c in f[::-1]:
        d=d*x+v
        v=v*x+c
    return v,d

def plateau():
    # Repeated products, three product groups, integer signed radius sums zero.
    rad=[Q(a*m,400) for m in (1,3) for a in (101,103,105,107)]
    sig=[1,-1,-1,1]*2
    h=[Q(1,len(rad))]*len(rad)
    j,N=10,7
    a,b=defaultdict(Q),defaultdict(Q)
    data={}
    for i,x in enumerate(rad):
        for l,y in enumerate(rad):
            p=(x*y)**2
            a[p]+=sig[i]*h[l]
            b[p]+=h[i]*h[l]*(x**-2+y**-2)*(y**-2-2*y**-4)
            base=Q(101,400)**2*3**(i//4+l//4)
            g=x*y*base**(2*j-1)
            data[p]=g/p**N,(Q(1,2)-N)*g/p**(N+1)
    f=[0]*N+interpolate(data)
    assert len(data)<len(rad)*(len(rad)+1)//2
    assert all(2*p*value(f,p)[1]==value(f,p)[0] for p in data)
    assert sum(a[p]*value(f,p)[0] for p in data)==0
    lhs=sum(c*sum((a[p]-2*k*b[p])*p**k for p in data) for k,c in enumerate(f) if c)
    rhs=-sum(b[p]*value(f,p)[0] for p in data)
    assert lhs==rhs!=0
    print('plateau: ordered products',len(rad)**2,'distinct',len(data),'degree',len(f)-1,'OK')

def sparse():
    z=S.Symbol('z')
    I=[1,3,6,8]
    cases=0
    for roots in [[(S.Rational(1,17),2),(S.Rational(3,4),1)],
                  [(1+S.I/10**9,1),(1-S.I/10**9,1),(S.Rational(1,2),1)]]:
        def col(e):
            return S.Matrix([S.diff(z**e,z,a).subs(z,x) for x,m in roots for a in range(m)])
        for exps,targets in [(I[0:3],range(9,17)),([8-i for i in I[0:3]],range(8,17))]:
            mat=S.Matrix.hstack(*[col(i) for i in exps])
            assert S.simplify(mat.det())!=0
            for j in targets:
                coeff=mat.inv()*col(j)
                assert (mat*coeff-col(j)).applyfunc(S.simplify)==S.zeros(3,1)
                cases+=1
    print('confluent and narrow complex nodes, forward and reversed:',cases,'OK')

def grid():
    rng=random.Random(444983)
    cases=0
    for L in range(2,31):
        d=2*L
        B=2*L+1
        for trial in range(10):
            nodes=[Q(1,B**rng.randrange(0,8*L)) for _ in range(L)]
            coeffs=[Q(0)]+[Q(1,B**rng.randrange(0,16*L)) for _ in range(d)]
            def state(r):
                return max((coeffs[i]*r**i,i) for i in range(1,d+1))[1],sum(x*r>=1 for x in nodes)
            r=1
            for _ in range(d+L+1):
                if state(r)==state(r*B**2):break
                r*=B**2
            else:raise AssertionError('no quiet interval')
            R=r*B
            m=state(r)[0]
            assert all(R*x<Q(1,B) or R*x>=B for x in nodes)
            assert all(B*c*R**i<=coeffs[m]*R**m for i,c in enumerate(coeffs) if i!=m)
            cases+=1
    print('exact quiet-interval checks',cases,'OK')

if __name__=='__main__':
    plateau()
    sparse()
    grid()
