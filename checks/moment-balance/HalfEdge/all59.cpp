#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using V = vector<int>;
// Boundary code, injective on partitions of a fixed positive area.
U code(const V& p) {
    U key=0;
    for (int i=0; i<(int)p.size(); ++i) {
        int a=p[i]+int(p.size())-1-i;
        assert(a>=0 && a<64);
        key |= U(1)<<a;
    }
    return key;
}
V transpose(const V& p) {
    V t(p.front());
    for(int a:p) for(int j=0;j<a;++j) ++t[j];
    return t;
}
unordered_map<U,U> prevLayer,nextLayer,seen;
U tested=0,canonical=0;
void visit(V& p,int n){
    U h=1;
    for(int i=0;i<(int)p.size();++i){
        if(i+1<(int)p.size()&&p[i]==p[i+1]) continue;
        bool drop=(p[i]==1);
        if(drop) p.pop_back(); else --p[i];
        h+=U(1000000007)*prevLayer.at(code(p));
        if(drop) p.push_back(1); else ++p[i];
    }
    U k=code(p),t=code(transpose(p));
    bool fresh=nextLayer.emplace(k,h).second; assert(fresh);
    U canonicalKey=min(k,t);
    auto item=seen.emplace(h,canonicalKey);
    if(!item.second && item.first->second!=canonicalKey){
        cerr<<"collision "<<n<<" "<<k<<" "<<item.first->second<<"\n";
        exit(1);
    }
    if(k<=t) ++canonical;
    ++tested;
}
void enumerate(V& p,int left,int maxpart,int n){
    if(!left){visit(p,n);return;}
    for(int i=min(left,maxpart);i>0;--i){
        p.push_back(i);enumerate(p,left-i,i,n);p.pop_back();
    }
}
int main(){
    V p; prevLayer[0]=1;
    for(int n=1;n<=59;++n){
        seen.clear(); nextLayer.clear();
        enumerate(p,n,n,n);
        cout<<n<<" "<<nextLayer.size()<<" "<<seen.size()<<"\n";
        prevLayer.swap(nextLayer);
    }
    cout<<"partitions "<<tested<<" conjugacy classes "<<canonical<<" no nontranspose collision\n";
}
