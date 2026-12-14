from audit import *
from pathlib import Path
import sympy as s, re,itertools
import sys
root=Path(sys.argv[1])
B=[poly(i) for i in range(15)]
L=[{}]
for k in range(1,15):
    f=B[k].copy()
    for i in range(1,k):
        for a,c in L[i].items():
            for b,d in B[k-i].items():add(f,plus(a,b),-Q(i,k)*c*d)
    L.append(f)
    assert f=={tuple(sorted(a,reverse=True)):Q(c,d) for a,c,d in json.load(open(root/'prior/log.json'))[str(k)]}
print('All logarithm coefficients match',sum(map(len,L)))
src=(root/'sieve.cpp').read_text()
h=s.symbols('h0:10')
v={'h':h}
for a,b in re.findall(r'v (d\d+)=red\((.*?)\);',src):
    assert re.fullmatch(r'(?:[+-]h\[[1-9]\](?:\*d[0-9]+)?)+',b)
    v[a]=s.expand(sum((1 if sign=='+' else -1)*h[int(j)]*(v[t] if t else 1) for sign,j,t in re.findall(r'([+-])h\[([1-9])\](?:\*(d[0-9]+))?',b)))
    I=[i for i in range(5) if int(a[1:])>>i&1]
    assert s.expand(v[a]-s.Matrix([[h[i+j+1] for i in I] for j in range(len(I))]).det(method='berkowitz'))==0,a
assert len(v)==32
print('All 31 minors match')
# Work directly in the first diagram's moments, before switching to the midpoint.
a=list(s.symbols('a0:15'))
n,x,m,y,V=a[1:6]
Z=(8*n+165)*x-2*y
H=(6*n**2+771*n+12312-4*m)/120
b=a.copy()
b[4]+=Z
b[6]+=Z*(H-2*n+s.Rational(639,4))
b[7]+=14*x*Z
b[9]+=18*x*Z*H
def delta(k):
    return s.expand(sum(s.Rational(c.numerator,c.denominator)*
         (prod(b[j] for j in p)-prod(a[j] for j in p)) for p,c in L[k].items()))
for k in range(1,11):assert not delta(k)
u,w=s.symbols('u w')
b[8]=u
b[10]=w
b[11]=a[11]-11*delta(11)
assert not delta(11)
e=delta(12)
assert e.coeff(u)==-38*x and e.coeff(w)==0
F=(((576*n-79248)*n+192*m-27119862)*n-3008*m-1115617023)
F=F*n-32640*x*x-384*m*m+10675092*m+11520*V+9274861800
D=-96*n*n+3024*n+64*m+163968
assert s.expand(11520*e+437760*x*(u-a[8])+Z*(x*F+D*(a[6]+b[6])/2))==0
b[13]=a[13]-13*delta(13)
assert not delta(13)
assert delta(14).coeff(w)==-46*x
print('First-diagram substitution L1..14 OK, SIMD numerator exact, slopes -38X and -46X')
from collections import Counter
assert Counter((k,tuple(sorted(p)),c) for k in range(11,15) for p,c in L[k].items() if max(p)>=4)==Counter((k,tuple(sorted(p)),Q(c,d)) for k,c,d,l,*p in (map(int,line.split()) for line in (root/'logs.dat').read_text().splitlines()) if k<=14)
for p in [11,13]:
    for k in range(11,15):
        for t,c in L[k].items():
            if max(t)<4:continue
            if k==p and t==(p,):assert c==Q(1,p)
            else:assert c.denominator%p
print('Reduced coefficient file and denominators at 11,13 OK')
