from itertools import combinations_with_replacement as choose
from check import obs
def small11():
 p=11
 powers=[[a**i%p for a in range(p)] for i in range(11)]
 seen={};counts=[0,0,0,0]
 for d in [1,4]:
  for pos in choose(range(p),d):
   P=[sum(u[a] for a in pos) for u in powers]
   for neg in choose([i for i in range(p) if i not in pos],d):
    def moment(i):return (P[i]-sum(powers[i][a] for a in neg))%p
    x=moment(2)
    if not 1<=x<=5:continue
    m,y=moment(1),moment(4)
    key=(m,x,moment(3),moment(5),(moment(7)-14*x*y)%p,((2*y-(8*m+165)*x)**2)%p)
    if d==1:seen[key]=[moment(i) for i in range(11)]
    else:
     counts[0]+=1
     if key not in seen:continue
     v=[moment(i) for i in range(11)]
     counts[1]+=1
     for k in (9,10):
      if int((obs(v,k)-obs(seen[key],k)).as_numer_denom()[0])%11:break
      counts[k-7]+=1
 print('p=11 tested, through 8,9,10:',counts)
 assert counts[-1]==0
if __name__=='__main__':small11()
