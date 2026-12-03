// Search a putative 19-member intersecting family on 11 points, max degree 7.
// A saturated seven-link has twelve disjoint triple pairs on its other ten sites.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
bool flower(Mask a,Mask b,Mask c){return (a&b)==(a&c)&&(a&b)==(b&c);}
int main(int argc,char**argv){
    assert(argc==2);
    ifstream in(argv[1]);assert(in);
    string line;int rootID=-1,roots=0;long long nodes=0,hits=0;
    while(getline(in,line)){
        istringstream s(line);int d;s>>d;if(d!=7)continue;++rootID;
        vector<Mask> fixed;Mask support=0;
        for(Mask t;s>>t;){support|=t;fixed.push_back(t|(1u<<10));}
        if(bit_width(support)>10)continue;
        int ex=0;for(int i=0;i<7;++i)for(int j=0;j<i;++j)ex+=((fixed[i]&fixed[j])==(1u<<10));
        if(ex!=12)continue;++roots;
        vector<Mask> candidate;
        for(Mask r=1;r<(1u<<10);++r){
            if(popcount(r)!=4)continue;
            if(all_of(fixed.begin(),fixed.end(),[&](Mask f){return bool(f&r);}))candidate.push_back(r);
        }
        // Each accepted family has a unique sequence of choices in this order.
        array<int,10> degree{};
        for(Mask f:fixed)for(int v=0;v<10;++v)degree[v]+=bool(f&(1u<<v));
        vector<Mask> rows=fixed;long long leaves=0,visits=0;
        auto go=[&](auto&& self,vector<Mask> const& pool)->void{
            int need=19-int(rows.size());++visits;
            if(need==0){++leaves;if(leaves==1){cout<<"witness";for(auto e:rows)cout<<' '<<e;cout<<endl;}return;}
            if(int(pool.size())<need)return;
            array<int,10> available{};for(Mask e:pool)for(int x=0;x<10;++x)available[x]+=bool(e&(1u<<x));
            int shortage=0;for(int x=0;x<10;++x)shortage+=max(0,7-degree[x]-min(need,available[x]));
            if(shortage>1)return;
            for(int j=0;j+need<=int(pool.size());++j){
                Mask e=pool[j],full=0;bool ok=true;
                for(int x=0;x<10;++x){
                    unsigned bit=1u<<x;int next=degree[x]+bool(e&bit);if(next>7)ok=false;if(next==7)full|=bit;
                }
                if(!ok)continue;
                vector<Mask> possible;
                for(int k=j+1;k<int(pool.size());++k){
                    Mask f=pool[k];if(!(e&f)||(f&full))continue;
                    if(none_of(rows.begin(),rows.end(),[&](Mask g){return flower(e,f,g);}))possible.push_back(f);
                }
                if(int(possible.size())<need-1)continue;
                for(int x=0;x<10;++x)degree[x]+=bool(e&(1u<<x));
                rows.push_back(e);self(self,possible);rows.pop_back();
                for(int x=0;x<10;++x)degree[x]-=bool(e&(1u<<x));
            }
        };
        go(go,candidate);nodes+=visits;hits+=leaves;
        cout<<"root "<<rootID<<" candidates "<<candidate.size()<<" nodes "<<visits<<" completions "<<leaves<<endl;
    }
    cout<<"total roots "<<roots<<" nodes "<<nodes<<" completions "<<hits<<endl;
}
