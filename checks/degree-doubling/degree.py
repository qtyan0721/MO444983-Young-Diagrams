from recover import *
C=[list(map(int,row.split())) for row in open("charges.txt")]
for a in [1,12]:
 G={moments(c,19)[8]:B(c,10108,36) for c in C if moments(c,19)[4]==a}
 def poly(val):return [val[0]%19]+[-sum(pow(i,18-j,19)*val[i] for i in range(19))%19 for j in range(1,19)]
 print(a)
 for k in range(20,27):
    v=poly([G[i][k] for i in range(19)]);print(k,[(i,w) for i,w in enumerate(v) if w])
