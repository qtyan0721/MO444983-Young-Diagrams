from fractions import Fraction as Q
def S(r,q):
    a=b=c=0
    for i in range(2,r+1,2):
        j=r+1-i
        a+=i*(2+int(i==q))
        if i==q:b+=Q(j*(j+1),2)
        c+=i*j*(int(abs(q-i-j)==1)+int(abs(i-j-q)==1)+int(abs(j-i-q)==1))
    return (a,b,c)
def raw(r,q):
    l=r+q+1
    sr,sq=S(r,q),S(q,r)
    x=Q(l*(l+1),2)+sum(sr)+sum(sq)
    y=Q(l+1,2)+Q(q+2-r,2)+(Q((q-1)**2,12) if q==r+2 else 0)
    K=Q((q-1)*q**3-q*(q*q-1),24)
    expected=-Q(r*(4*q+r+4),2)+(K/q if q==r+2 else 0)
    return (x+y)/2-l*(l+1),expected,sr,sq
# Compare the unsimplified finite sums with the closed forms used in Lean.
count=0
for r in range(2,82,2):
    for q in range(r+2,102,2):
        value,expected,s,t=raw(r,q)
        assert value==expected
        assert s[0]+t[0]==r*(r+2)//2+q*(q+2)//2+r
        assert s[1]+t[1]==(q+1-r)*(q+2-r)//2
        assert s[2]+t[2]==int(q==r+2)*r*(r+1)*(r+2)//12+(q+r)*(q+2-r)//4+(q+r+2)*(q-r)//4
        count+=1
print('closed forms and sums agree:',count,'pairs')
