from itertools import combinations_with_replacement as choose
from check import obs
def check(p):
 counts=[0]*4
 seen={}
 powers=[[pow(a,i,p) for a in range(p)] for i in range(12)]
 for d in [2,3]:
  for pos in choose(range(p),d):
   P=[sum(u[a] for a in pos) for u in powers]
   for neg in choose([i for i in range(p) if i not in pos],d):
    def moment(i):return (P[i]-sum(powers[i][a] for a in neg))%p
    x=moment(2)
    if not 1<=x<=p//2:continue
    m,y=moment(1),moment(4)
    key=(m,x,moment(3),moment(5),(moment(7)-14*x*y)%p,((2*y-(8*m+165)*x)**2)%p)
    if d==2:seen.setdefault(key,[]).append([moment(i) for i in range(12)])
    elif key in seen:
     v=[moment(i) for i in range(12)]
     for w in seen[key]:
      counts[0]+=1
      for k in (9,10,11):
       assert k<p
       if int((obs(v,k)-obs(w,k)).as_numer_denom()[0])%p:break
       counts[k-8]+=1
 print(p,counts,flush=True)
 assert not counts[-1]
if __name__=='__main__':
 for p in [11,13,17,19,23]:check(p)
