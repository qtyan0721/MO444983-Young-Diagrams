// g++ -O3 -std=c++17 scan.cpp -o scan
#include <algorithm>
#include <vector>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cassert>
#include <cstdlib>
using namespace std;
using I = long long;
using Part = array<I,5>;
vector<Part> parts[41];
void genrows(int n,int m,int h,Part a,int w) {
 if(!n){parts[w].push_back(a);return;}
 for(int l=1;l<=min(n,m);l++){
   Part b=a;
   for(int j=0;j<l;j++){
     I z=1;for(int k=0;k<=4;k++){b[k]+=z;z*=j-h;}
   }
   genrows(n-l,l,h+1,b,w);
 }
}
struct Pair{
 int a,b;
 I v0,v1,u1,u2,u3,u4;
 I x(I t)const{return v0*t+4*v1;}
 I y(I t)const{return u1*t+2*u2;}
 I z(I t)const{return u1*t*t*t+6*u2*t*t+16*u3*t+16*u4;}
};
uint64_t mix(uint64_t x) {
 x ^= x >> 33; x *= 0xff51afd7ed558ccdULL;
 x ^= x >> 33; return x;
}
int main(int argc,char**argv){
 int N=argc==2?atoi(argv[1]):23;assert(1<=N && N<=40);
 for(int k=0;k<=N;k++)genrows(k,k,0,{},k);
 for(int w=1;w<=N;w++){
   vector<Pair> p;
   for(int k=0;k<=w;k++)for(int a=0;a<(int)parts[k].size();a++)for(int b=0;b<(int)parts[w-k].size();b++){
     Part A=parts[k][a],B=parts[w-k][b];
     p.push_back({a,b,A[0]-B[0],A[1]-B[1],A[1]+B[1],A[2]+B[2],A[3]+B[3],A[4]+B[4]});
   }
   int n=p.size(),m=1;while(m<n*2)m*=2;
   vector<int> head(m),next(n);
   int count=0,ident=0;
   auto emit=[&](int i,int j,I t){
     Pair a=p[i],b=p[j];
     if(a.v0==-b.v0 && a.a==b.b && a.b==b.a)return;
     // If t=0, all three moments agree identically.
     printf("%d %lld %lld %d %d %lld %d %d\n",w,t,(w+a.v0)/2,a.a,a.b,(w+b.v0)/2,b.a,b.b);
     count++;if(t==0)ident++;
   };
   I limit=w*(w-1);
   for(I t=1;t<=limit;t+=2){
     fill(head.begin(),head.end(),-1);
     for(int i=0;i<n;i++){
       auto &a=p[i];
       I x=a.x(t),y=a.y(t);
       int k=mix(uint64_t(x)*1000000007u+y)&(m-1);
       for(int j=head[k];j>=0;j=next[j]){
         auto &b=p[j];
         if(x==b.x(t)&&y==b.y(t)&&a.z(t)==b.z(t)){
           if(a.v0==b.v0 && a.u1==b.u1 && a.u3==b.u3)continue;
           emit(i,j,t);
         }
       }
       next[i]=head[k];head[k]=i;
     }
   }
   fill(head.begin(),head.end(),-1);
   for(int i=0;i<n;i++){
     auto &a=p[i];
     int k=mix(uint64_t(a.v0)*1000000007u+a.v1)&(m-1);
     for(int j=head[k];j>=0;j=next[j]){
       auto &b=p[j];
       if(a.v0!=b.v0 || a.v1!=b.v1)continue;
       I u=a.u1-b.u1,v=2*(b.u2-a.u2);
       if(!u){
         if(v)continue;
         u=a.u3-b.u3;v=b.u4-a.u4;
         if(!u){if(!v)emit(i,j,0);continue;}
       }
       if(v%u)continue;
       I t=v/u;
       if(t>limit && (t&1) && (__int128(a.u1-b.u1)*t+6*(a.u2-b.u2))*t*t+16*__int128(a.u3-b.u3)*t+16*(a.u4-b.u4)==0)
         emit(i,j,t);
     }
     next[i]=head[k];head[k]=i;
   }
   fflush(stdout);fprintf(stderr,"%d %d %d %d\n",w,n,count,ident);
 }
}
