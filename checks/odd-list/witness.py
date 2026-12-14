from lift import *
c=(2,1,-9,-4,2,-2,9,1,1,2,-3)
p=11
tag=area(p,c)%121
b=obs(p,c,tag,20)
suffix=[]
for d in decode(p,tag,b):
 d=list(d);d[0]-=sum(d)
 s=(tag-area(p,d))%121//11*11
 d[0]-=s;d[1]+=s
 v=packed(p,d,23)
 assert v[:21]==b
 suffix.append(v[21:])
assert sorted(suffix)==[(4,1,0),(4,1,6)]
print('p=11, tag',tag,'two suffixes at degrees 21..23',suffix)
for p in (19,23):
 c=[1,0,-1]+[0]*(p-3)
 tag=area(p,c)%(p*p)
 print('p, exact area',p,area(p,c))
 v=decode(p,tag,obs(p,c,tag,2*p-2),True)
 assert v==[canonical(p,c)]
 print('after all prefix checks',len(v))
