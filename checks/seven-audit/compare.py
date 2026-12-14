from pathlib import Path
from collections import Counter
from math import comb,prod
import sys,hashlib
root=Path(sys.argv[1])
primes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61]
A={47:15,59:32,61:45}
def digest(s): return hashlib.sha256(s.read_bytes()).hexdigest()
for file in ('sieve.cpp','logs.dat','prior/log.json'):
    print(file,digest(root/file))
def parse(txt):
    sums=[];pairs=[];hits=[]
    for s in txt.splitlines():
        if s.startswith('split14'):hits.append(s)
        elif s.startswith('p '):pairs.append(s)
        else:sums.append(s)
    return sums,pairs,hits
def hashed(rows):return hashlib.sha256(('\n'.join(sorted(rows))+'\n').encode()).hexdigest()
total=0
sums=[];pairs=[];hits=[]
for p in primes:
    for d,file in [(4,'out'),(5,'five')]:
        s,r,h=parse(Path(file+str(p)).read_text())
        assert len(s)==1
        a,b,c,_,_,e,*_=map(int,s[0].split())
        assert (a,b,c,e)==(p,d,comb(p+6-d,7-d),len(r))
        assert len(h)==sum(all(x.split(',')[0]==x.split(',')[1] for x in row.split()[6:]) for row in r)
        if d==4:
            total+=comb(c,2)
            if p in A:
                assert len(h)==1 and int(h[0].split()[4])==A[p]
            else:assert not h
        else: assert not h
        sums+=s;pairs+=r;hits+=h
assert [hashed(sums),hashed(pairs),hashed([' '.join(h.split()[:3]) for h in hits])] == ['f828d897a9653f37a5bf831fcbbd0feffa5b00b55f2db108893ec4408eb743b2', 'cb6105946207f0d71019249c620ec1df3e38ca4ffe71bb81f152f0bbfa83159d', 'f0e1aa15e175ce51470773a261cb2f291ecfc8d5cf135b984d01553be5204cc8']
print('All summary lines and residual rows matched',len(sums),len(pairs))
print(*hits,sep='\n')
M=360*prod(p for p in primes if p not in A)
T=prod(A)
q=[i for i in range(-(T//2),T//2+1) if all(i*M%p in (0,a) for p,a in A.items())]
assert len(q)==8 and min(abs(i) for i in q if i)==5734 and M*5734>124*8000**5
print('M',M,'T',T,'classes',q,'limit',M*5734)
removed=sum(comb(comb(p+2,3),2) for p in [67,73])
print('3 vs 4 pair counts',total+removed,total,removed,'saved fraction',removed/(total+removed))
