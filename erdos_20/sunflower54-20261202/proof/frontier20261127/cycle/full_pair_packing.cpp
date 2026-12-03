// Bound the deficiency of the graph induced by rows with 20 disjoint neighbors.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
struct Component {int r,a,cross;};
int main(int argc,char**argv){
    assert(argc==2);
    int maxD=stoi(argv[1]),worst=29;
    for(int full=57-maxD;full<=55;++full){
        int low=56-full,best=full%2;
        // Every proposed Tutte set is disjoint from its residual components.
        for(int s=0;s<=min(full,20);++s){
            int remain=full-s;
            vector<Component> types;
            for(int r=1;r<=remain;++r)for(int a=1;a<=min(20,r);++a){
                if((r>1&&a==r)||r>=(a+1)*(a+2)/2)continue;
                int internal=2*min(r*min(a,r-1)/2,r*r/4);
                int cross=max(0,20*r-internal);
                if(cross<=(low+s)*a)types.push_back({r,a,cross});
            }
            // Cut demand from the full components cannot exceed 20s plus the
            // sum of degrees of all low rows. At least one low row has deficit 2.
            int supply=20*s+19*low-1;
            using State=pair<int,int>;
            vector<map<State,int>> dp(remain+1);
            dp[0][{0,0}]=0;
            for(int z=0;z<remain;++z)for(auto const& [state,used]:dp[z]){
                auto [ind,odd]=state;
                for(auto [r,a,q]:types){
                    if(z+r>remain||ind+a>20||used+q>supply)continue;
                    auto& states=dp[z+r];State key{ind+a,odd+(r%2)};
                    auto it=states.find(key);
                    if(it==states.end()||used+q<it->second)states[key]=used+q;
                }
            }
            for(auto [state,q]:dp[remain])best=max(best,state.second-s);
        }
        int pairs=(full-best)/2;worst=min(worst,pairs);
        cout<<"full "<<full<<" low "<<low<<" deficiency at most "<<best<<" matching at least "<<pairs<<'\n';
    }
    cout<<"unconditional for budget "<<maxD<<" full pairs at least "<<worst<<endl;
}
