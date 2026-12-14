"""Check the cubic at p=19 by exact minor sums. No Pfaffian needed for the proof."""
from recover import B,charge
from minors import obs,area
from itertools import islice
from functools import cache
@cache
def probe(v):
    m=v[1]
    c=[(t+9)%19-9 for t in charge(v)]
    c[0]-=sum(c)
    h=(m-area(c,19))//19%19
    h=(h+9)%19-9
    for i in range(abs(h)):
        u=1 if h>0 else -1
        c[2*i]-=u*19
        c[2*i+1]+=u*19
    assert area(c,19)%361==m
    y=tuple(islice(obs(c,19),23))
    assert tuple(B(c,m,22))==y
    return y
def coeff(i,j,m,k):
    def f(a,b):
        M=[0]*19;M[1]=m;M[i]=a;M[j]=b
        return probe(tuple(M))[k]
    return (f(1,1)-f(1,0)-f(0,1)+f(0,0))%19
for m in range(2):
    rows=[(k,coeff(8,12,m,k),coeff(2,18,m,k)) for k in [21,22]]
    assert rows==[(21,17,17),(22,13-2*m,4-2*m)]
    print('mixed coefficients',m,rows)
