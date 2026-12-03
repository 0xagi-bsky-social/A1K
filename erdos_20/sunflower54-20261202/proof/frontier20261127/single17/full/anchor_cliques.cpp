// Construct cliques on literal fourth sets conditional on one selected row.
// The Python consumer checks every pair against its root witness or the anchor.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Bits=vector<uint64_t>;
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
void mark(Bits& a,int i){a[i/64]|=uint64_t(1)<<(i%64);}
bool has(const Bits& a,int i){return (a[i/64]>>(i%64))&1;}
int first(const Bits& a){for(size_t i=0;i<a.size();++i)if(a[i])return i*64+countr_zero(a[i]);return -1;}
vector<int> read_vec(){int n;cin>>n;vector<int> v(n);for(int& a:v)cin>>a;return v;}
int main(){
    int n,B,limit;cin>>n>>B>>limit;auto root=read_vec(),Y=read_vec(),reps=read_vec();
    vector<int> rows;
    for(int r:Y)for(int U=0;U<(1<<B);++U)if(popcount((unsigned)r)+popcount((unsigned)U)==4)rows.push_back(r|(U<<n));
    int count=rows.size(),words=(count+63)/64;vector<Bits> edges(count,Bits(words));
    for(int j=0;j<count;++j)for(int i=0;i<j;++i){
        for(int w:root)if(sf(rows[i],rows[j],w)){mark(edges[i],j);mark(edges[j],i);break;}
    }
    for(int r:reps){
        int anchor=r|(((1<<(4-popcount((unsigned)r)))-1)<<n),rootindex=find(rows.begin(),rows.end(),anchor)-rows.begin();if(rootindex==count)return 2;
        Bits allowed(words);vector<int> candidates;
        for(int j=0;j<count;++j)if(j!=rootindex&&!has(edges[rootindex],j)){mark(allowed,j);candidates.push_back(j);}
        auto local=edges;
        for(int j:candidates)for(int i:candidates){
            if(i>=j)break;
            if(sf(rows[i],rows[j],anchor)){mark(local[i],j);mark(local[j],i);}
        }
        vector<int> degree(count);
        for(int i:candidates)for(int w=0;w<words;++w)degree[i]+=popcount(local[i][w]&allowed[w]);
        sort(candidates.begin(),candidates.end(),[&](int i,int j){return degree[i]>degree[j]||(degree[i]==degree[j]&&i<j);});
        set<vector<int>> all;
        for(size_t j=0;j<candidates.size();++j){
            int seed=candidates[j];Bits avail=allowed;
            for(int w=0;w<words;++w)avail[w]&=local[seed][w];
            vector<int> clique{seed};
            for(int i:candidates)if(has(avail,i)){
                clique.push_back(i);
                for(int w=0;w<words;++w)avail[w]&=local[i][w];
            }
            if(clique.size()<3)continue;
            sort(clique.begin(),clique.end());all.insert(clique);
        }
        vector<vector<int>> greedy(all.begin(),all.end());
        sort(greedy.begin(),greedy.end(),[](auto& a,auto& b){return a.size()>b.size()||(a.size()==b.size()&&a<b);});
        vector<int> hits(count);
        for(int turn=0;turn<limit&&!greedy.empty();++turn){
            size_t best=0;int score=-1;
            for(size_t j=0;j<greedy.size();++j){
                int price=0;for(int i:greedy[j])price+=12/(1+min(11,hits[i]));
                if(price>score){score=price;best=j;}
            }
            auto chosen=greedy[best];greedy.erase(greedy.begin()+best);
            cout<<r<<' '<<chosen.size();for(int i:chosen){cout<<' '<<rows[i];++hits[i];}cout<<'\n';
        }
    }
}
