"""Optional fast CRT backend for a Linux x86-64 python-flint 0.9.0 wheel.
Use the direct FLINT integer resultants in run.py for a portable replay.
"""
import time
from flint import fmpz
from ctypes import *
import flint,glob,os,sys
from multiprocessing import get_context
from math import ceil,log2
lib=CDLL(glob.glob(os.path.dirname(flint.__file__)+'/../python_flint.libs/libflint*.so*')[0])
def fun(name,r,*args):
 f=getattr(lib,name);f.restype=r;f.argtypes=list(args);return f
P0=c_void_p;U=c_ulong
prime=fun('n_nextprime',U,U,c_int)
init=fun('nmod_poly_init',None,P0,U)
clear=fun('nmod_poly_clear',None,P0)
reduce0=fun('fmpz_poly_get_nmod_poly',None,P0,P0)
res=fun('nmod_poly_resultant',U,P0,P0)
def cast0(a):
 z=create_string_buffer(512)
 fun('fmpz_poly_init',None,P0)(z)
 assert fun('fmpz_poly_set_str',c_int,P0,c_char_p)(z,(str(len(a))+'  '+' '.join(map(str,a))).encode())==0
 return z
def calc(seq):
 out=[]
 polys=[create_string_buffer(512) for _ in F]
 for p in seq:
  for a,f in zip(polys,F):
   init(a,p);reduce0(a,f)
  out.append((p,res(polys[0],polys[1]),res(polys[0],polys[2])))
  for a in polys:clear(a)
 return out
def bound(a,b):
 def ht(v):return max(x.bit_length()+5*i for i,x in enumerate(v))+((len(v)-1).bit_length()+1)//2
 return b.degree()*ht(a)+a.degree()*ht(b)-5*a.degree()*b.degree()+2
def join(a,b):
 m,x,y=a;n,u,v=b
 t=pow(m,-1,n)
 return m*n,x+m*((u-x)*t%n),y+m*((v-y)*t%n)
def merge(seq):
 if len(seq)==1:return tuple(map(fmpz,seq[0]))
 k=len(seq)//2
 return join(merge(seq[:k]),merge(seq[k:]))
def fast(aa):
 global F
 F=list(map(cast0,aa))
 b=max(bound(aa[0],f) for f in aa[1:]);print('bound',b)
 t=time.time();p=2**62;seq=[]
 for _ in range(1+b//62):
  p=prime(p,1)
  if all(f.leading_coefficient()%p for f in aa):seq.append(p)
 assert len(seq)*62>=b
 import flint as fl
 for p,x,y in calc(seq[:3]):
  a,b0,c=[fl.nmod_poly([int(u%p) for u in v],p) for v in aa]
  assert x==a.resultant(b0) and y==a.resultant(c)
 print('prepared',len(seq),time.time()-t)
 with get_context('fork').Pool(7) as pool:
  out=[]
  for j,block in enumerate(pool.imap(calc,[seq[i:i+200] for i in range(0,len(seq),200)])):
   out+=block
   if j%30==0:print(len(out),time.time()-t,flush=True)
 print('merging')
 m,x,y=merge(out)
 assert m.bit_length()>b
 x=min(x,m-x);y=min(y,m-y)
 print('done',x.bit_length(),y.bit_length(),time.time()-t)
 return int(x.gcd(y))
