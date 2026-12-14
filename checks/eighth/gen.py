from coefficient import L,Q
def mod(v):return v.numerator*pow(v.denominator,-1,11)%11
print('#include <array>\nusing V=std::array<int,11>;')
for k in range(7,18):
 terms={}
 for i,v in L[k].items():
  r=i
  if k==11 and r==(11,):
   assert v==Q(1,11)
   continue
  j=tuple(sorted(1+(t-1)%10 for t in r))
  terms[j]=(terms.get(j,0)+mod(v))%11
 if k==11:
  # coefficient of x^j in (x^11-x)/11 as a polynomial on -5..5
  for j in range(1,11):
   a=-sum((x**11-x)//11*x**(10-j) for x in range(-5,6))%11
   terms[j,]=(terms.get((j,),0)+a)%11
  for j in range(1,6):
   r=(j,10-j)
   terms[r]=(terms.get(r,0)+(6 if j==5 else 1))%11
 print('inline int f%d(const V& q){return (0'%k)
 for j,c in terms.items():
  if c and set(j)&{4,6,7,8,9,10}:
   print('+%dLL*'%c+'*'.join('q[%d]'%x for x in j))
 print(')%11;}')
