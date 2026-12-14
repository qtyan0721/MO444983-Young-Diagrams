from itertools import combinations_with_replacement as comb
from collections import defaultdict,Counter
from quickdec import charge,obs
def seeds(p):
 D=defaultdict(list)
 for v in comb(range(p),5):
  b=c=d=e=f=0
  for u in v:
   b,c,d,e,f=b-u,c-b*u,d-c*u,e-d*u,f-e*u
  h=b%p;k=c%p
  x=(h*k-d)*pow(8,-1,p)%p
  if not 1<=x<=p//2:continue
  j=(e+8*x*h)%p
  l=(h*j-f)*pow(2*x,-1,p)%p
  n=(l-2*k+639)*pow(8,-1,p)%p
  D[n,x,k,h].append((j,v))
 for (n,x,k,h),u in D.items():
  for j,a in u:
   for i,b in u:
    if j>i:
     z=(j-i)*pow(2,-1,p)%p
     yield n,x,k,z,tuple((sum(pow(v,t,p) for v in a)-sum(pow(v,t,p) for v in b))%p for t in range(p))
def worker(args):
 p,rows=args
 stat=Counter(); answers=[]
 best=(0,(),())
 for n,x,k,z,d in rows:
  m=[0]*p
  m[1:5]=[n,x,(180*k+6*n*n+531*n+31482)*pow(4,-1,p)%p,((8*n+165)*x*pow(2,-1,p)+4*z)%p]
  assert d[4]==(-8*z)%p and d[7]==(14*x*d[4])%p
  def check(v,limit):
   a=charge(p,v)
   b=charge(p,[(s+r)%p for s,r in zip(v,d)])
   return [(j-i)%p for i,j in zip(obs(p,a,n,limit),obs(p,b,n,limit))]
  def rec(v,t):
   nonlocal best
   if t>p+6:
    diff=check(v,min(2*p-2,p+11))
    end=next((i for i,x in enumerate(diff) if x),len(diff))
    if end==len(diff):
     diff=check(v,2*p-2)
     end=next((i for i,x in enumerate(diff) if x),len(diff))
    best=max(best,(end,tuple(v),d))
    stat['end',end]+=1
    if end==2*p-1:answers.append((tuple(v),d))
    return
   def slot(k):return k-(5 if k%2 else 7)
   jmin=min(slot(t),slot(t+1))
   end=min(p+6,2*jmin+3)
   assert t<=end
   slots=[slot(i) for i in range(t,min(end,p+5)+1)]
   base=check(v,end)[t:]
   cols=[]
   for j in slots:
    v[j]=1
    cols.append([(x-y)%p for x,y in zip(check(v,end)[t:],base)])
    v[j]=0
   M=list(map(list,zip(*cols,[-b%p for b in base])))
   piv=[];free=[]
   for col,j in enumerate(slots):
    q=len(piv)
    i=next((i for i in range(q,len(M)) if M[i][col]),None)
    if i is None:
     free.append(col)
     continue
    M[q],M[i]=M[i],M[q]
    a=pow(M[q][col],-1,p)
    M[q]=[x*a%p for x in M[q]]
    for u in range(len(M)):
     if u!=q and M[u][col]:
      M[u]=[(x-M[u][col]*y)%p for x,y in zip(M[u],M[q])]
    piv.append(col)
   if any(row[-1] for row in M[len(piv):]):
    stat['excluded',end]+=1
    return
   stat['nullity at '+str(end),len(free)]+=1
   from itertools import product
   for values in product(range(p),repeat=len(free)):
    for col,x in zip(free,values):v[slots[col]]=x
    for row,col in zip(M,piv):
     v[slots[col]]=(row[-1]-sum(row[i]*x for i,x in zip(free,values)))%p
    rec(v,end+1)
   for j in slots:v[j]=0
  rec(m,11)

 return stat,best,answers
def solve(p,pool):
 rows=sorted(set(seeds(p)))
 print('prime, seeds',p,len(rows),flush=True)
 total=Counter();mx=(0,(),())
 for j,(stat,best,answers) in enumerate(pool.imap(worker,[(p,rows[i:i+20]) for i in range(0,len(rows),20)])):
  assert not answers,(p,answers[:1])
  total.update(stat);mx=max(mx,best)
  if j%50==49:print('processed',20*(j+1),flush=True)
 print(p,sorted(total.items()),flush=True)
 print('best',p,mx,flush=True)
if __name__=='__main__':
 from multiprocessing import Pool
 import sys
 with Pool(6) as pool:
  for p in map(int,sys.argv[1:]):solve(p,pool)
