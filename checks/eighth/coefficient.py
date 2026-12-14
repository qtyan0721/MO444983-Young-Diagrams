from fractions import Fraction as Q
L=[{} for _ in range(21)]
for row in open('coefficients.txt'):
 k,v,*m=row.split()
 t=tuple(map(int,m))
 assert t not in L[int(k)]
 L[int(k)][t]=Q(v)
