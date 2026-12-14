#include <bits/stdc++.h>
#include "funcs.h"
using namespace std;
long long cnt[18];
#define EACH(i) for(int i=0;i<11;i++)
#define SAME(i) if(f##i(a)!=f##i(b))continue;cnt[i]++
void last(V a,V b){
 int g=b[7],h=b[9];
 EACH(u){
  a[8]=u;
  EACH(v){
   b[8]=v;
   SAME(11);
   SAME(12);
   EACH(z){
    a[10]=0;b[10]=z;
    SAME(13);
    EACH(t){
     a[7]=t;b[7]=(g+t)%11;
     SAME(14);
     EACH(l){
      a[10]=l;b[10]=(z+l)%11;
      SAME(15);
      SAME(16);
      EACH(r){
       a[9]=r;b[9]=(r+h)%11;
       SAME(17);
       assert(f7(a)==f7(b)&&f8(a)==f8(b)&&f9(a)==f9(b)&&f10(a)==f10(b));
       assert(f11(a)==f11(b)&&f12(a)==f12(b)&&f13(a)==f13(b));
       assert(f14(a)==f14(b)&&f15(a)==f15(b)&&f16(a)==f16(b));
       for(int i=1;i<=10;i++)cout<<a[i]<<" ";
       for(int i=1;i<=10;i++)cout<<b[i]<<" ";
       cout<<"\n";
      }
     }
    }
   }
  }
 }
}
int main(){
 EACH(n)for(int x=1;x<=5;x++)EACH(y)EACH(r)for(int s=r+1;s<11;s++)EACH(d){
  V a={0,n,x,y,r,d},b={0,n,x,y,s,d};
  EACH(g){
   b[7]=g;
   SAME(7);
   SAME(8);
   EACH(u)EACH(v)EACH(w){
    a[6]=u;b[6]=v;b[9]=w;
    SAME(9);
    SAME(10);
    last(a,b);
   }
  }
 }
 for(int i=7;i<=17;i++)cerr<<"L"<<i<<" "<<cnt[i]<<"\n";
}
