"""Exact interpolation on all diagrams through weight seven."""
from test import parts,stats,profile
from math import prod, factorial
from fractions import Fraction as Q
S=[d for n in range(8) for d in parts(n,n)]
G={():[1]}
M=[]
for D in S:
 n=sum(D)
 if D:G[D]=profile(D,G)
 p=stats(D)[0]
 row=[Q(prod(p[j-1] for j in idx)) for idx in S]
 row += [Q(factorial(n)*G[D][n-k],factorial(n-k)*G[D][-1]) if n>=k else Q(0) for k in (3,4,5,7)]
 M.append(row)
for i in range(len(S)):
 j=next(j for j in range(i,len(S)) if M[j][i])
 M[i],M[j]=M[j],M[i]
 M[i]=[x/M[i][i] for x in M[i]]
 for j in range(len(S)):
  if j!=i and M[j][i]:
   M[j]=[x-M[j][i]*y for x,y in zip(M[j],M[i])]
print('rank',len(S))
for col,k in enumerate((3,4,5,7)):
 found={}
 for idx,row in zip(S,M):
  a=row[len(S)+col]
  if not a:continue
  assert sum(idx)<=k
  known={3:{1},4:{1,3},5:{1,2,3},7:{1,2,3,5}}[k]
  if set(idx)<=known and idx.count(2)%2==0:continue
  found[idx]=a
 assert found=={3:{(3,):1},4:{(2,2):1},5:{(5,):1},7:{(7,):1,(4,2):-16}}[k],found
 print('B',k,'new terms (indices shifted by one):',found)
