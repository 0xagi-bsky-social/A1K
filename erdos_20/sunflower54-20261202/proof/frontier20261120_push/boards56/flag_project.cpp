// Project complete rank-three links onto the five named vertices of a fixed cycle or path.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;using U=unsigned;
vector<int> sites(U t){vector<int> v;while(t){v.push_back(countr_zero(t));t&=t-1;}return v;}
int main(int argc,char**argv){
    if(argc<3)return 1;int mode=0,offset=1;if(argv[1][0]=='-'){mode= -stoi(argv[1]);offset=2;}vector<U> target;for(int i=offset;i<argc;++i)target.push_back(stoul(argv[i]));sort(target.begin(),target.end());map<vector<U>,vector<vector<int>>> images;set<vector<int>> buckets;int logical=0,d;
    while(cin>>d){vector<U> F(d);U all=0;for(U& r:F){cin>>r;all|=r;}++logical;
        vector<U> nine;
        if(mode&&d>=9){
            vector<bool> done(d);
            for(int a=0;a<d;++a)if(!done[a]){
                vector<unsigned> C{F[a]};U span=F[a];done[a]=true;
                for(int b=0;b<(int)C.size();++b)for(int i=0;i<d;++i)if(!done[i]&&(F[i]&C[b])){done[i]=true;C.push_back(F[i]);span|=F[i];}
                if(C.size()<9)continue;
                bool intersects=true;for(U r:C)for(U t:C)if(!(r&t))intersects=false;
                if(intersects)nine.push_back(span);
            }
        }
        for(int p:sites(all)){if(mode){bool inside=false,outside=false;for(U t:nine){if(t>>p&1)inside=true;else outside=true;}if(outside||(mode==2&&inside)||(mode==3&&!inside))continue;}U used=0;vector<U> paired;for(auto r:F)if(r>>p&1){paired.push_back(r^(1u<<p));used|=paired.back();}if(paired.size()!=target.size()||popcount(used)!=5)continue;
            auto named=sites(used);array<int,32> label{};for(int i=0;i<5;++i)label[named[i]]=i;vector<U> graph;
            for(auto r:paired){U y=0;for(int z:sites(r))y|=1u<<label[z];graph.push_back(y);}sort(graph.begin(),graph.end());
            if(!images.count(graph)){auto& out=images[graph];vector<int> k={0,1,2,3,4};do{vector<U> visit;for(U r:graph){U y=0;for(int z:sites(r))y|=1u<<k[z];visit.push_back(y);}sort(visit.begin(),visit.end());if(visit==target)out.push_back(k);}while(next_permutation(k.begin(),k.end()));}
            vector<U> exterior;for(U r:F)if(!(r>>p&1))exterior.push_back(r);
            vector<array<int,3>> hits(exterior.size());for(int i=0;i<(int)exterior.size();++i)for(int j=0;j<(int)exterior.size();++j)if(i!=j)hits[i][popcount(exterior[i]&exterior[j])]++;
            for(const auto& k:images[graph]){vector<array<int,4>> signatures;for(int i=0;i<(int)exterior.size();++i){U r=exterior[i],t=0;for(int z:sites(r&used))t|=1u<<k[label[z]];signatures.push_back({int(t),hits[i][0],hits[i][1],hits[i][2]});}sort(signatures.begin(),signatures.end());vector<int> result;for(auto x:signatures)result.insert(result.end(),x.begin(),x.end());buckets.insert(result);}
        }
    }
    cout<<logical<<' '<<buckets.size()<<'\n';for(auto& v:buckets){cout<<v.size();for(int y:v)cout<<' '<<y;cout<<'\n';}
}
