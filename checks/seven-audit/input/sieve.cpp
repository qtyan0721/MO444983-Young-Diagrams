#include <omp.h>
#include <immintrin.h>
#include<bits/stdc++.h>
using namespace std;
#ifndef MOD
#define MOD 29
#endif
constexpr int P=MOD;
inline int f(int a){return (unsigned)(a+10000000*P)%P;}
int inv[150];
struct term{int c;vector<int> v;};
vector<term> L[30];
int ev(int k,int *a,int*b){
 int z=0;
 for(auto &t:L[k]){
  int l=t.c,r=l;
  for(int i:t.v){l=l*a[i]%P;r=r*b[i]%P;}
  z+=r-l;
 }
 return f(z);
}
struct Node{int u[28];};
vector<Node> V;
void rec(Node a,int k,int from){
 if(k==0){V.push_back(a);return;}
 for(int x=from;x<P;x++){
  Node b=a;int w=1;
  for(int i=1;i<=26;i++)w=w*x%P,b.u[i]=(b.u[i]+w)%P;
  rec(b,k-1,x);
 }
}
inline void series(int*b,int*h,int m,int end){
 for(int i=m;i<=end;i++){
  int z=0;for(int j=1;j<=i;j++)z+=b[j]*h[i-j];
  h[i]=f(-z*inv[i]);
 }
}
// Solve h times denominator (constant 1) for length d, check numerator degree.
bool pade(int*h,int d,int end,int*q){
 int t[13][8]={},col[7]={},r=0;
 for(int i=0;i<end-d;i++)for(int j=0;j<=d;j++) t[i][j]=h[j==d?d+i+1:d+i-j];
 for(int j=0;j<d;j++){
  int i=r;while(i<end-d&&!t[i][j])i++;
  if(i==end-d)continue;
  swap(t[i],t[r]);int b=inv[t[r][j]];
  for(int l=j;l<=d;l++)t[r][l]=t[r][l]*b%P;
  for(i=r+1;i<end-d;i++)for(int l=j+1;l<=d;l++)t[i][l]=f(t[i][l]-t[i][j]*t[r][l]);
  col[r++]=j;
 }
 for(int i=r;i<end-d;i++)if(t[i][d])return false;
 q[0]=1;for(int i=1;i<=d;i++)q[i]=0;
 for(int i=r-1;i>=0;i--){
  int z=t[i][d];for(int j=col[i]+1;j<d;j++)z+=q[j+1]*t[i][j];
  q[col[i]+1]=f(-z);
 }
 return true;
}
struct alignas(128) Stats{long long a[32];};
Stats stats[64];
#define ST stats[omp_get_thread_num()].a
long long cnt[9];
int K;

void strip(int *a,int d){
 while(d&&!a[d])d--;
 for(int x=1;x<P&&d;x++)while(d){
  int z=0;for(int i=0;i<=d;i++)z=(z*x+a[i])%P;
  if(z)break;
  for(int i=1;i<d;i++)a[i]=f(a[i]+x*a[i-1]);
  a[d--]=0;
 }
}
bool finish(int*a,int*b,int*h,int*q,int d,int end){
 int N[7]={},y[28]={};
 for(int i=0;i<=d;i++)for(int j=0;j<=i;j++)N[i]=(N[i]+h[j]*q[i-j])%P;
 int a1[28]={},a2[28]={};
 for(int j=1;j<=26;j++){
  int x=j<=d?-j*N[j]:0,w=j<=d?-j*q[j]:0;
  for(int i=1;i<=d&&i<j;i++)x-=N[i]*a1[j-i],w-=q[i]*a2[j-i];
  a1[j]=f(x);a2[j]=f(w);y[j]=f(x-w);
 }
 for(int j=1;j<=end;j++)assert(y[j]==b[j]);
 ST[10]++;
 for(int k=11;k<=K;k++){
  if(k==P)continue;
  if(ev(k,a,y))return false; ST[k]++;
  if(k==14){
   int c[7]={},e[7]={};copy(N,N+d+1,c);copy(q,q+d+1,e);
   strip(c,d);strip(e,d);
   #pragma omp critical
   {cout<<"p "<<P<<" d "<<d<<" unsplit residues ";
   for(int i=0;i<=d;i++)cout<<c[i]<<","<<e[i]<<" ";cout<<endl;}
   if(equal(c,c+d+1,e)) {
    _Pragma("omp critical")
    {cout<<"split14 "<<P<<" "<<d<<endl;}
   }
  }
 }
 #pragma omp critical
 {cnt[4]++;if(cnt[4]<=5){cerr<<"hit "<<P<<" "<<d<<" ";for(int i=1;i<=10;i++)cerr<<a[i]<<","<<y[i]<<" ";cerr<<endl;}}
 return true;
}
void next10(int*a,int*b,int*h,int d){
 int q[7],r=f(-46*b[2]);
 int v=P==13?a[13]:f(-ev(13,a,b)*13);b[13]=v;
 int z=ev(14,a,b);
 if(!r&&z)return;
 for(int t=r?f(-z*inv[r]):0;t<P;t++){
  b[10]=t;b[13]=f(v+26*b[2]*t);
  series(b,h,10,min(11,P-1));
  if(pade(h,d,min(11,P-1),q))finish(a,b,h,q,d,min(11,P-1));
  if(r)break;
 }
}
void next8(int*a,int*b,int d,int R){
 int h[15]={1},q[7];
 for(int t=R;t<P;t++){
  b[8]=t;
  series(b,h,1,9);
  if(d==5||pade(h,d,9,q)){
   ST[9]++;
   b[10]=b[11]=b[13]=0;
   b[11]=P==11?a[11]:f(-11*ev(11,a,b));
   next10(a,b,h,d);
  }
  if(P!=19)break;
 }
}
#ifdef SIMD
using v=int __attribute__((vector_size(64)));
using uv=unsigned __attribute__((vector_size(64)));
struct pack{v w[10];};
vector<pack> vv;
inline v red(v x){
 return (v)(((uv)(x+100000*P))%(unsigned)P);
}
inline v divx(v x){
 v y; for(int i=0;i<16;i++)y[i]=inv[x[i]];
 return y;
}
inline unsigned mask(const Node& a,const pack& b){
 v u[10],h[10];
 for(int i=1;i<10;i++)u[i]=red(a.u[i]+(i%2?b.w[i]:-b.w[i]));
 v n=u[1],x=u[2],m=u[3],z=red((8*n+165)*x-2*u[4]);
 v H=red(red(6*n*n+771*n+12312-4*m)*inv[120%P]);
 v deltaSix=red(z*(H-2*n+f(639*inv[4])));
 v W=red(u[6]+inv[2]*deltaSix);
 v B=red(red(red((576%P)*n-79248%P)*n+192%P*m-27119862%P)*n-3008%P*m-1115617023%P);
 B=red(B*n-32640%P*x*x-384%P*m*m+10675092%P*m+11520%P*u[5]+int(9274861800LL%P));
 v D=red(-96*n*n+3024*n+64*m+163968);
 v R=red(-red(x*B+D*W)*divx(red(437760%P*x)));
 u[4]=red(u[4]+z);u[6]=red(u[6]+deltaSix);u[7]=red(u[7]+14*x*z);
 u[8]=red(u[8]+z*R);u[9]=red(u[9]+18*red(x*z)*H);
 for(int i=1;i<=9;i++){
  v y=u[i];for(int j=1;j<i;j++)y+=u[j]*h[i-j];
  h[i]=red(-y*inv[i]);
 }
 v d1=red(+h[1]);
 v d2=red(+h[2]);
 v d4=red(+h[3]);
 v d8=red(+h[4]);
 v d16=red(+h[5]);
 v d3=red(-h[2]*d2+h[3]*d1);
 v d5=red(-h[2]*d4+h[4]*d1);
 v d9=red(-h[2]*d8+h[5]*d1);
 v d17=red(-h[2]*d16+h[6]*d1);
 v d6=red(-h[3]*d4+h[4]*d2);
 v d10=red(-h[3]*d8+h[5]*d2);
 v d18=red(-h[3]*d16+h[6]*d2);
 v d12=red(-h[4]*d8+h[5]*d4);
 v d20=red(-h[4]*d16+h[6]*d4);
 v d24=red(-h[5]*d16+h[6]*d8);
 v d7=red(+h[3]*d6-h[4]*d5+h[5]*d3);
 v d11=red(+h[3]*d10-h[4]*d9+h[6]*d3);
 v d19=red(+h[3]*d18-h[4]*d17+h[7]*d3);
 v d13=red(+h[3]*d12-h[5]*d9+h[6]*d5);
 v d21=red(+h[3]*d20-h[5]*d17+h[7]*d5);
 v d25=red(+h[3]*d24-h[6]*d17+h[7]*d9);
 v d14=red(+h[4]*d12-h[5]*d10+h[6]*d6);
 v d22=red(+h[4]*d20-h[5]*d18+h[7]*d6);
 v d26=red(+h[4]*d24-h[6]*d18+h[7]*d10);
 v d28=red(+h[5]*d24-h[6]*d20+h[7]*d12);
 v d15=red(-h[4]*d14+h[5]*d13-h[6]*d11+h[7]*d7);
 v d23=red(-h[4]*d22+h[5]*d21-h[6]*d19+h[8]*d7);
 v d27=red(-h[4]*d26+h[5]*d25-h[7]*d19+h[8]*d11);
 v d29=red(-h[4]*d28+h[6]*d25-h[7]*d21+h[8]*d13);
 v d30=red(-h[5]*d28+h[6]*d26-h[7]*d22+h[8]*d14);
 v d31=red(+h[5]*d30-h[6]*d29+h[7]*d27-h[8]*d23+h[9]*d15);

 return _mm512_cmpeq_epi32_mask(d31,v{}) & _mm512_cmpneq_epi32_mask(x,v{}) & _mm512_cmpneq_epi32_mask(z,v{});
}
#endif
int main(int argc,char**argv){
 int d=atoi(argv[1]);K=atoi(argv[2]);assert(P>=11&&P<=109&&K<=26&&K<2*P);
 for(int i=1;i<P;i++)for(int j=1;j<P;j++)if(i*j%P==1)inv[i]=j;
 ifstream in("logs.dat");int k,l;string c,e;
 auto read=[](string s){int z=0;for(char c:s)if(c!='-')z=(10*z+c-'0')%P;return s[0]=='-'?f(-z):z;};
 while(in>>k>>c>>e>>l){
  term t;t.v.resize(l);for(int&i:t.v)in>>i;
  if(k>K||k==P)continue;
  assert(read(e));t.c=read(c)*inv[read(e)]%P;L[k].push_back(t);
 }
 assert(L[12].size()>4);
 rec(Node{},7-d,0);
 assert(omp_get_max_threads()<=64&&P<=61&&K==20);
 #ifdef SIMD
 assert(P>=29);
 vv.resize((V.size()+15)/16);
 for(int j=0;j<(int)V.size();j++)for(int k=1;k<=9;k++)vv[j/16].w[k][j%16]=V[j].u[k];
 #endif
 double start=clock();
 #pragma omp parallel for schedule(dynamic,16)
 for(int i=0;i<(int)V.size();i++){
  int a[28]={},b[28]={};
  for(int jj=0;jj<i;jj+=16){
   unsigned bits=65535;
   #ifdef SIMD
   if(d==4)bits=mask(V[i],vv[jj/16]);
   #endif
   while(bits){
   int j=jj+__builtin_ctz(bits);bits&=bits-1;if(j>=i)break;
   for(int k=1;k<=26;k++)a[k]=f(V[i].u[k]+(k%2?1:-1)*V[j].u[k]);
   int X=a[2],n=a[1],m=a[3],Z=f((8*n+165)*X-2*a[4]);
   if(!X||!Z)continue;
   int H=f((6*n*n+771*n+12312-4*m)*inv[120%P]);
   for(int k=1;k<=5;k++)b[k]=a[k];
   b[4]=f(a[4]+Z);b[6]=f(a[6]+Z*(H-2*n+f(639*inv[4])));
   b[7]=f(a[7]+14*X*Z);b[9]=f(a[9]+18*X*Z%P*H);
   b[8]=b[10]=b[11]=0;
   #ifdef SIMD
   int W=f(a[6]+inv[2]*f(b[6]-a[6]));
   int B=f(f(f((576%P)*n-79248%P)*n+192%P*m-27119862%P)*n-3008%P*m-1115617023%P);
   B=f(B*n-32640%P*X*X-384%P*m*m+10675092%P*m+11520%P*a[5]+int(9274861800LL%P));
   int D=f(-96*n*n+3024*n+64*m+163968);
   int R=f(-f(X*B+D*W)*inv[f(437760%P*X)]);
   next8(a,b,d,f(a[8]+Z*R));continue;
   #else
   b[11]=P==11?a[11]:f(-11*ev(11,a,b));
   int z=ev(12,a,b);
   if(P==19&&z)continue;
   next8(a,b,d,f(z*inv[38*X%P]));
   #endif
  }
  }
 }
 cout<<P<<" "<<d<<" "<<V.size();
 for(int k:{9,10,14,15,16,18,20}){
  long long z=0;for(auto&t:stats)z+=t.a[k];cout<<" "<<z;
 }
 cout<<" "<<cnt[4]<<endl;
 assert(!cnt[4]);
}
