// Lower bound the degree deficit of a triangle-free graph from a Tutte barrier.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
struct Type{int size,independent,odd,missing;};
int main(int argc,char**argv){
    assert(argc>=3&&argc<=5);int n=stoi(argv[1]),erased=stoi(argv[2]),floorDegree=argc>=4?stoi(argv[3]):0;
    int pairs=argc==5?stoi(argv[4]):0;assert(pairs>=0&&2*pairs<=erased);
    constexpr int bound=20, inf=100000;
    int minimum=inf;
    for(int s=0;s+2<=bound;++s){
        int sep=s+erased,remain=n-sep,required=s+2+(n-erased)%2;if(remain<required)continue;
        vector<Type> types;
        for(int r=1;r<=remain-required+1;++r)for(int a=1;a<=min(r,bound-required+1);++a){
            if(r>1&&a>=r)continue;
            // Closed neighborhoods of a maximal independent set cover the component.
            if(r>a*(a+1))continue;
            int degree=min(a,r-1);
            int twiceInternal=2*min(r*degree/2,r*r/4);
            int cross=(sep-2*pairs)*a+pairs*min(2*a,r);
            if(twiceInternal+cross<floorDegree*r)continue;
            // Each separator vertex has an independent neighborhood in this component.
            int missing=max(0,bound*r-twiceInternal-cross);
            types.push_back({r,a,r%2,missing});
        }
        using State=pair<int,int>;
        vector<map<State,int>> dp(remain+1);dp[0][{0,0}]=0;
        for(int used=0;used<remain;++used)for(auto [key,shortage]:dp[used]){
            auto [alpha,odds]=key;
            for(auto [r,a,o,loss]:types){
                if(used+r>remain||alpha+a>bound)continue;
                int k=min(required,odds+o);if(bound-alpha-a<required-k)continue;
                auto& tab=dp[used+r];auto slot=State(alpha+a,k);auto it=tab.find(slot);
                if(it==tab.end()||shortage+loss<it->second)tab[slot]=shortage+loss;
            }
        }
        int best=inf;for(auto [key,v]:dp.back())if(key.second>=required)best=min(best,v);
        minimum=min(minimum,best);cout<<"erased "<<erased<<" separator "<<s<<" necessary deficit "<<best<<'\n';
    }
    cout<<"minimum "<<minimum<<endl;
}
