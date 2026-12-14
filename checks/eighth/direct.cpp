#include <bits/stdc++.h>
using namespace std;
const int N=23,P=11;
int f[N+1][N+1],h=33;
int mod(int x){int r=x%P;return r<0?r+P:r;}
void init(){
 for(int s=0;s<=N;s++){
   f[s][0]=1;
   for(int k=0;k<h-s;k++)for(int i=N;i>0;i--)f[s][i]=mod(f[s][i]-k*f[s][i-1]);
 }
}
struct Minor{int n,a[6],b[6],sg;};
vector<Minor> terms[N+1];
void rec(int a,int b,int k,Minor m){
 for(int i=a;i+k+1<=N;i++)for(int j=b;k+i+j+1<=N;j++){
   Minor q=m;q.a[q.n]=i;q.b[q.n]=j;q.n++;
   q.sg=m.sg*(j%2?-1:1);
   terms[k+i+j+1].push_back(q);
   if(q.n<6)rec(i+1,j+1,k+i+j+1,q);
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
 int c[6][6],d=1;
 for(int i=0;i<m.n;i++)for(int j=0;j<m.n;j++)c[i][j]=M[a[i]][b[j]];
 for(int i=0;i<m.n;i++){
  int j=i;while(j<m.n&&!c[j][i])j++;
  if(j==m.n)return 0;
  if(i!=j){swap(c[i],c[j]);d=-d;}
  d=mod(d*c[i][i]);
  static const int inv[]={0,1,6,4,3,9,2,8,7,5,10};
  for(int k=i+1;k<m.n;k++){
   int t=c[k][i]*inv[c[i][i]];
   for(int l=i+1;l<m.n;l++)c[k][l]=mod(c[k][l]-t*c[i][l]);
  }
 }
 return d;
}
using V=array<int,11>;
V charge(V q){
 V c={};
 for(int i=0;i<=10;i++){
  int x=i-5,t=1;
  for(int j=10;j>=1;j--){c[i]=mod(c[i]-q[j]*t);t=mod(t*x);}
 }
 for(int j=0;j<=10;j++){
  int a=0;
  for(int i=0;i<=10;i++){
   int t=c[i];for(int k=0;k<j;k++)t=mod(t*(i-5));
   a+=t;
  }
  assert(mod(a)==q[j]);
 }
 return c;
}
int area(V c){
 int v=0;c[0]-=accumulate(c.begin(),c.end(),0);
 for(int i=0;i<11;i++)v+=i*c[i]+11*c[i]*(c[i]-1)/2;
 return v;
}
struct Jet {
 int A[N+1][N+1]={};
 Jet(V c,int tag,int lift=0){
  int s=mod((area(c)-tag)/11);
  assert((area(c)-tag)%11==0);
  int d[N+1]={};
  copy(f[0],f[0]+N+1,d);
  for(int r=1;r<P;r++)for(int k=0;k<c[r];k++)
    for(int j=N;j>0;j--)d[j]=mod(d[j]-r*d[j-1]);
  // transfer 11*(-s mod 11) beads from runner 0 to 1
  for(int k=0;k<mod(-s);k++)for(int j=N;j>=11;j--)d[j]=mod(d[j]-d[j-11]);
  for(int j=N;j>=22;j--)d[j]=mod(d[j]+lift*d[j-22]);
  for(int j=0;j<=N;j++)d[j]=mod(d[j]-f[0][j]);
  for(int i=1;i<=N;i++){
    A[0][i-1]=mod(-d[i]);
    for(int j=i+1;j<=N;j++)d[j]=mod(d[j]-d[i]*f[i][j-i]);
  }
  for(int a=1;a<N;a++)for(int b=0;b+a<N;b++)
    A[a][b]=mod(A[a-1][b+1]-(a+b)*A[a-1][b]+A[a-1][0]*A[0][b]);
 }
 int val(int k){
  memcpy(M,A,sizeof M);
  int s=0;for(auto &m:terms[k])s+=m.sg*det(m);
  return mod(s);
 }
};
int main(int argc,char**argv){
 init();Minor m={};m.sg=1;rec(0,0,0,m);
 int cnt[N+2]={};
 V q={},r={};
 int start=argc>1?atoi(argv[1]):18;int step=argc>2?atoi(argv[2]):1;
 while(cin>>q[1]){
  for(int i=2;i<=10;i++)cin>>q[i];
  for(int i=1;i<=10;i++)cin>>r[i];
  assert(cin);
  V x=charge(q),y=charge(r);
  for(int a=q[1];a<121;a+=11*step){
   Jet X(x,a),Y(y,a);
   int k=start;
   while(k<=N&&X.val(k)==Y.val(k))k++;
   if(k<18){cerr<<"Failed "<<k<<"\n";return 1;}
   cnt[k]++;
   if(k>=22){
    assert(k==23);
    for(int v=0;v<11;v++){
     Jet Xv(x,a,v),Yv(y,a,v);
     for(int j:{22,23}){assert(Xv.val(j)==X.val(j));assert(Yv.val(j)==Y.val(j));}
    }
    cout<<k<<" "<<a;
    for(int t:x)cout<<" "<<t;
    for(int t:y)cout<<" "<<t;
    cout<<"\n";
   }
  }
 }
 assert(cnt[18]==329296 && cnt[19]==30096 && cnt[20]==2937 && cnt[21]==297 && cnt[22]==0 && cnt[23]==11 && !cnt[24]);
 for(int i=start;i<=N+1;i++)cerr<<"First difference "<<i<<": "<<cnt[i]<<"\n";
}
