// Prefix B modulo an odd prime from a packed charge vector and area tag.
// For this test harness p <= 61, degree <= 62. All pfaffian pivots have constant term 1.
#include <cassert>
#include <vector>
using namespace std;
constexpr int N=62;
struct S { int x[N+1]; };
static void times(S& z,const S& x,const S& y,int p,int n){
 for(int i=0;i<=n;i++){int v=0;for(int j=0;j<=i;j++)v+=x.x[j]*y.x[i-j];z.x[i]=v%p;}
}
extern "C" void evaluate(int p,int tag,const int* c,int n,int* out){
 assert(3<=p && p<=61 && p%2 && n>=1 && n<=N);
 int h=2*p*((n+2*p-1)/(2*p));
 auto mod=[&](int x){int r=x%p;return r<0?r+p:r;};
 int m=0,sum=0;
 if(tag>=0)for(int i=1;i<p;i++){
  assert(0<=c[i]&&c[i]<p);
  sum+=c[i];m+=i*c[i]+p*c[i]*(c[i]-1)/2;
 }
 m+=p*sum*(sum+1)/2;
 assert(tag<0 || (tag-m)%p==0);
 int d[N+1]={1},f[N+1][N+1]={},M[N+1][N+1]={};
 for(int s=0;s<=n;s++){
  f[s][0]=1;
  for(int j=0;j<h-s;j++)for(int k=n;k;k--)f[s][k]=mod(f[s][k]-j*f[s][k-1]);
 }
 for(int j=0;j<=n;j++)d[j]=f[0][j];
 for(int i=1;i<p;i++)for(int v=1;v<=n;v*=p)
  for(int k=0;k<(c[i]/v)%p;k++)
   for(int j=n;j>=v;j--)d[j]=mod(d[j]-i*d[j-v]);
 int t=tag<0 ? 0 : mod((tag-m)/p);
 for(int i=n;i>=p;i--)d[i]=mod(d[i]-t*d[i-p]);
 for(int i=1;i<=n;i++)d[i]=mod(d[i]-f[0][i]);
 for(int i=1;i<=n;i++){
  M[0][i-1]=mod(-d[i]);
  for(int j=i+1;j<=n;j++)d[j]=mod(d[j]-d[i]*f[i][j-i]);
 }
 for(int a=1;a<n;a++)for(int b=0;a+b<n;b++)
   M[a][b]=mod(M[a-1][b+1]-(a+b)*M[a-1][b]+M[a-1][0]*M[0][b]);
 int k=n+n%2;
 static thread_local S A[N][N];
 // A = [I | shifted M] J [I | shifted M]^T. Keep upper triangle.
 for(int i=0;i<k;i++)for(int j=i+1;j<k;j++){
  int b=k-1-i,cj=k-1-j;
  auto &z=A[i][j].x;
  z[0]=1;for(int r=1;r<=n;r++)z[r]=0;
  for(int a=0;a+cj<n;a++)z[1+a+cj]+=M[a][cj];
  for(int a=0;a+b<n;a++)z[1+a+b]-=M[a][b];
  for(int a=0;2+2*a+b+cj<n;a++)
   for(int l=a+1;2+a+l+b+cj<=n;l++)
    z[2+a+l+b+cj]+=M[a][b]*M[l][cj]-M[l][b]*M[a][cj];
  for(int l=1;l<=n;l++)z[l]=mod(z[l]);
 }
 S ans={{1}};
 for(int i=0;i<k;i+=2){
  S inv={{1}},tmp;
  const auto &u=A[i][i+1];
  assert(u.x[0]==1);
  for(int a=1;a<=n;a++){
   int v=0;for(int b=1;b<=a;b++)v+=u.x[b]*inv.x[a-b];
   inv.x[a]=mod(-v);
  }
  times(tmp,ans,u,p,n);
  for(int l=0;l<=n;l++)ans.x[l]=tmp.x[l];
  // Consecutive pivot rows coincide to order k-i-2.
  // Normalize only the high-order difference by the pivot.
  int v=k-i-1;
  S Q[N];
  for(int a=i+2;a<k;a++){
   for(int l=v;l<=n;l++)Q[a].x[l]=mod(A[i][a].x[l]-A[i+1][a].x[l]);
   for(int j=n;j>=2*v;j--){
    int t=Q[a].x[j];
    for(int r=v;r<=j-v;r++)t+=Q[a].x[r]*inv.x[j-r];
    Q[a].x[j]=t%p;
   }
  }
  for(int a=i+2;a<k;a++)for(int b=a+1;b<k;b++){
   // Each unnormalized pivot entry has constant 1, then gap k-b.
   for(int l=v;l<=n;l++){
    int t=A[a][b].x[l]-Q[a].x[l]+Q[b].x[l];
    for(int j=v;j<=l-(k-b);j++)t-=Q[a].x[j]*A[i+1][b].x[l-j];
    for(int j=v;j<=l-(k-a);j++)t+=Q[b].x[j]*A[i+1][a].x[l-j];
    A[a][b].x[l]=mod(t);
   }
  }
 }
 for(int i=0;i<=n;i++)out[i]=ans.x[i];
}
