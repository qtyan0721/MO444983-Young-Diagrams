#include <bits/stdc++.h>
using namespace std;
const int N=12,P=7;
int f[N+1][N+1],h=49;
int mod(int x){int r=x%P;return r<0?r+P:r;}
void init(){
 for(int s=0;s<=N;s++){
   f[s][0]=1;
   for(int k=0;k<h-s;k++)for(int i=N;i>0;i--)f[s][i]=mod(f[s][i]-k*f[s][i-1]);
 }
}
struct Minor{int n,a[3],b[3],sg;};
vector<Minor> terms[N+1];
void rec(int a,int b,int k,Minor m){
 for(int i=a;i+k+1<=N;i++)for(int j=b;k+i+j+1<=N;j++){
   Minor q=m;q.a[q.n]=i;q.b[q.n]=j;q.n++;
   q.sg=m.sg*(j%2?-1:1);
   terms[k+i+j+1].push_back(q);
   if(q.n<3)rec(i+1,j+1,k+i+j+1,q);
 }
}
int M[N+1][N+1];
int det(const Minor &m){
 const int *a=m.a,*b=m.b;
 if(m.n==1)return M[a[0]][b[0]];
 auto x=M[a[0]],y=M[a[1]];
 if(m.n==2)return x[b[0]]*y[b[1]]-x[b[1]]*y[b[0]];
 auto z=M[a[2]];
 if(m.n==3)return x[b[0]]*(y[b[1]]*z[b[2]]-y[b[2]]*z[b[1]])-x[b[1]]*(y[b[0]]*z[b[2]]-y[b[2]]*z[b[0]])+x[b[2]]*(y[b[0]]*z[b[1]]-y[b[1]]*z[b[0]]);
 abort();
}
// The first six base-7 digits specify c_1,...,c_6. Later digits
// freely prescribe coefficients of a unit series in u^7.
void make(int code,int n){
 int d[N+1]={};
 copy(f[0],f[0]+n+1,d);
 for(int r=1;r<P;r++){
  int x=code%P;code/=P;
  for(int k=0;k<x;k++)for(int j=n;j>0;j--)d[j]=mod(d[j]-r*d[j-1]);
 }
 int raw[N+1];copy(d,d+n+1,raw);
 for(int i=P;i<=n;i+=P){
  int x=code%P;code/=P;
  for(int j=i;j<=n;j++)d[j]=mod(d[j]+x*raw[j-i]);
 }
 for(int j=0;j<=n;j++)d[j]=mod(d[j]-f[0][j]);
 for(int s=1;s<=n;s++){
  M[0][s-1]=mod(-d[s]);
  for(int j=s+1;j<=n;j++)d[j]=mod(d[j]-d[s]*f[s][j-s]);
 }
 for(int a=1;a<n;a++)for(int b=0;b+a<n;b++)
   M[a][b]=mod(M[a-1][b+1]-(a+b)*M[a-1][b]+M[a-1][0]*M[0][b]);
}
int value(int k){
 int s=0;for(auto &m:terms[k])s+=m.sg*det(m);
 return mod(s);
}
int tr(int code){
 int c[P]={};for(int i=1;i<P;i++){c[i]=code%P;code/=P;c[0]-=c[i];}
 int a=0;for(int i=P-1;i>=1;i--)a=a*P+mod(-c[P-1-i]);
 return a;
}
using U=uint64_t;
int area(int code){
 int c[P]={},a=0;
 for(int i=1;i<P;i++){c[i]=code%P;code/=P;c[0]-=c[i];}
 for(int i=0;i<P;i++)a+=i*c[i]+P*c[i]*(c[i]-1)/2;
 return (a+49-P*code)%49;
}
int main(){
 init();Minor m={};m.sg=1;rec(0,0,0,m);
 const int lim=117649;
 vector<pair<U,int>> states;
 vector<pair<U,int>> shortkeys;
 for(int c=0;c<lim;c++)if(c<=tr(c))for(int u=0;u<7;u++){
  int code=c+lim*u;
  make(code,N);
  U key=area(code);
  for(int k=1;k<=N;k++){
    key=key*7+value(k);
    if(k==N-1)shortkeys.emplace_back(key,code);
  }
  states.emplace_back(key,code);
 }
 sort(states.begin(),states.end());
 sort(shortkeys.begin(),shortkeys.end());
 int previous=0;
 for(int i=1;i<(int)states.size();i++){
   assert(states[i-1].first!=states[i].first);
   previous+=shortkeys[i-1].first==shortkeys[i].first;
 }
 assert(states.size()==412972);
 cout<<"States: "<<states.size()<<". Duplicate keys at degree 11 (beyond first in group): "<<previous<<". At 12: 0.\n";
}
