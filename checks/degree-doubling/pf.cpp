// Evaluate the prefix, including the constant, on a charge residue and area tag.
#include <vector>
#include <cassert>
using std::vector;
using P=vector<int>;
extern "C" void prefix(int p,const int* c,int tag,int K,int* out){
 assert(p>=3 && p<=101 && 0<K && K<=2*p-2);
 auto red=[p](long long a){return int((a%p+p)%p);};
 int N=K+K%2;
 long long s=0,sum=0;
 for(int i=0;i<p;i++){
    assert(c[i]>=0 && c[i]<p); sum+=c[i];
    s+=2LL*i*c[i]+1LL*p*c[i]*c[i];
 }
 // runner zero absorbs the total, then transfer p multiples from 0 to 1
 s+=1LL*p*sum*(sum-2*c[0]);
 assert(sum%p==0 && s%2==0 && (tag-s/2)%p==0);
 int digit=red((tag-s/2)/p);
 P a(K+1);a[0]=1;
 for(int r=1;r<p;r++)
    for(int i=0;i<c[r];i++)
       for(int j=K;j>=1;j--)a[j]=red(a[j]-r*a[j-1]);
 for(int j=K;j>=p;j--)a[j]=red(a[j]-digit*a[j-p]);
 P v(N+1);vector<P> C(N,P(K+1));
 // f_(h-d)/f_h at infinity, in variable 1/X
 P b(K+1);b[0]=1;
 for(int d=1;d<=K;d++){
    for(int j=1;j<=K-d;j++)b[j]=red(b[j]-d*b[j-1]);
    v[d]=red(-a[d]);
    for(int j=d;j<=K;j++)a[j]=red(a[j]+v[d]*b[j-d]);
 }
 for(int j=0;j<K;j++){
    for(int d=1;d+j<=K;d++)C[N-d][d+j]=v[d];
    for(int d=1;d+j<K;d++)
       v[d]=red(v[d+1]-(d+j)*v[d]+C[N-1][j+1]*C[N-d][d]);
 }
 auto mul=[K,p](P& z,const P& x,const P& y,int sign){
    for(int i=0;i<=K;i++)if(x[i]){
       int s=sign*x[i];
       for(int j=0;j<=K-i;j++)z[i+j]+=s*y[j];
    }
    for(int& u:z)u=(u%p+p)%p;
 };
 vector<vector<P>> A(N,vector<P>(N,P(K+1)));
 for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
    auto &z=A[i][j];z[0]=1;
    for(int a=1;a<=K;a++){
       z[a]+=C[j][a]-C[i][a];
       for(int b=1;b<=K-a;b++){
         int u=a+i-N,v=b+j-N;
         z[a+b]+=C[i][a]*C[j][b]*((v>u)-(u>v));
       }
    }
    for(int& u:z)u=red(u);
 }
 P pf(K+1);pf[0]=1;
 for(int i=0;i<N;i+=2){
    P inv(K+1),tmp(K+1);
    auto &t=A[i][i+1];assert(t[0]==1);inv[0]=1;
    for(int a=1;a<=K;a++){
       int s=0;
       for(int b=1;b<=a;b++)s+=t[b]*inv[a-b];
       inv[a]=red(-s);
    }
    mul(tmp,pf,t,1);pf.swap(tmp);
    for(int j=i+2;j<N;j++){
       P u(K+1),v(K+1);
       mul(u,inv,A[i][j],1);mul(v,inv,A[i+1][j],1);
       for(int k=j+1;k<N;k++){
          mul(A[j][k],u,A[i+1][k],-1);mul(A[j][k],v,A[i][k],1);
       }
    }
 }
 for(int j=0;j<=K;j++)out[j]=pf[j];
}
