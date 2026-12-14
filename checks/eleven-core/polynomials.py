from shift import parts,coef
from fractions import Fraction as Q
from math import prod
def join(x,y):return tuple(sorted(x+y))
def build(n):
 B=[{():Q(1)}];L=[{}]
 for k in range(1,n+1):
    v={a:Q(b) for j in range(1,k+1) for a in parts(j) if (b:=coef(k,a))}
    B.append(v)
    z={a:k*b for a,b in v.items()}
    for i in range(1,k):
        for a,b in L[i].items():
            for c,d in B[k-i].items():
                y=join(a,c)
                z[y]=z.get(y,0)-i*b*d
    z={a:b/k for a,b in z.items() if b}
    L.append(z)
    assert all(sum(I)<=k for I in v)
    assert all((q.denominator%11) or (k==11 and I==(11,) and q==Q(1,11)) for I,q in z.items())
 return B,L
