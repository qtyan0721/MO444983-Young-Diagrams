from solve import *
def F(k):
 return sum(r*prod(M[i] for i in I) for I,r in terms(k))
def uses(A,allowed):
 assert all(t in allowed or A.degree(t)<=0 for t in M[1:]),A
init()
uses(F(3)-9*a,[n])
uses(F(4)-10*x**2,[n,a])
uses(F(5)-8*c,[n,x,a])
uses(F(7)-2*e,M[1:7:2]+[x,b])
uses(F(9)-11*x*d-3*g,[n,x,a,b,c,e])
uses(F(10)-8*x*d-8*g,[n,x,a,b,c,e])
assert (11*8-3*8)%13
uses(F(11)-11*x*f-6*l,M[1:8]+[g])
uses(F(12)-3*x*f-7*l,M[1:8]+[g])
assert (11*7-3*6)%13
uses(F(13)+x*h,M[1:10]+[l])
uses(F(15)+2*x*o,M[1:12])
Z=lambda k:F(k).compose(x,R.zero)
uses(Z(7)-2*e,[n,a,c])
uses(Z(8)-5*b**2,[n,a,c,e])
uses(Z(9)-3*g,[n,a,c,e,b])
uses(Z(11)-6*l,[n,a,c,e,b,d,g])
odds=[n,a,c,e,g,l]
for r in range(4,13,2):
 def cut(k):
    A=Z(k)
    for i in range(4,r,2):A=A.compose(M[i],R.zero)
    return A
 uses(cut(2*r)-M[r]**2*pow(2*r,-1,13),odds)
 for t in range(r+2,13,2):
    k=r+t+1
    if k<13:continue
    uses(cut(k)-M[r]*M[t]*(-1 if k==13 else -2),odds+M[r:t:2])
print('easy cases passed')
uses(Z(11).compose(b,R.zero)-6*l,[n,a,c,e,g])
