// Keep correlated point weight, cell scores and pair intersection multiplicities.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
#include "../support/twin_flags.hpp"
using Key=array<int,10>;
using Features=array<short,91>;
struct Record {
    int key,loss;Features value;
    auto operator<=>(const Record&)const=default;
};
int slot(int a,int b,int overlap){
    if(a>b)swap(a,b);
    int before=a*7-a*(a-1)/2;
    return 7+3*(before+b-a)+overlap-1;
}
int main(int argc,char**argv){
    if(argc!=4)return 2;
    ifstream rows(argv[1]),keys(argv[2]);ofstream out(argv[3]);
    if(!rows||!keys||!out)return 3;
    map<Key,int> ids;Key k;int keycount=0;
    while(keys>>k[0]){for(int i=1;i<10;i++)keys>>k[i];assert(ids.emplace(k,keycount++).second);}
    set<Record> chunk;long long lengths=0,stored=0;int d,n,w,loss;
    auto flush=[&](){for(auto& r:chunk){out<<r.key<<" "<<r.loss;for(short a:r.value)out<<" "<<a;out<<"\n";}stored+=chunk.size();chunk.clear();};
    while(rows>>d>>n>>w>>loss){
        vector<unsigned> tri(d),site(n+1);vector<int> score(d);
        for(auto& r:tri)rows>>r;
        for(int& v:score)rows>>v;
        vector<PairInfo> flags;for(int i=0;i<n;i++)flags.push_back(pair_info(tri,i));flags.emplace_back();
        for(int i=0;i<d;i++)for(int j=0;j<n;j++)if(tri[i]>>j&1)site[j]|=1u<<i;
        for(int a=0;a<=n;a++)for(int b=min(a+1,n);b<=n;b++)for(int c=min(b+1,n);c<=n;c++){
            if(site[a]&site[b]&site[c])continue;
            int flag[3]={flags[a].flag(b,c),flags[b].flag(a,c),flags[c].flag(a,b)};
            int hist[7]={};array<int,20> trace{};
            for(int i=0;i<d;i++){trace[i]=((site[a]>>i)&1)+2*((site[b]>>i)&1)+4*((site[c]>>i)&1);hist[trace[i]]++;}
            array<int,3> perm{0,1,2};vector<pair<int,array<int,7>>> hits;
            do{
                array<int,7> remap{};Key key{};
                for(int j=0;j<7;j++){
                    for(int t=0;t<3;t++)if(j>>t&1)remap[j]|=1<<perm[t];key[remap[j]]=hist[j];}
                for(int j=0;j<3;j++){int u=j==0?1:0,v=j==2?1:2;key[7+perm[j]]=perm[u]<perm[v]?flag[j]:swap_flag(flag[j]);}
                auto f=ids.find(key);if(f!=ids.end())hits.emplace_back(f->second,remap);
            }while(next_permutation(perm.begin(),perm.end()));
            if(hits.empty())continue;
            Features local{};bool blocks=false;
            for(int i=0;i<d;i++){
                int g=trace[i];local[g]+=score[i];
                for(int j=0;j<i;j++){
                    int z=trace[j];
                    int overlap=1+popcount(tri[i]&tri[j])-popcount(unsigned(g&z));assert(1<=overlap&&overlap<=3);
                    local[slot(g,z,overlap)]++;
                    blocks|=(g==z&&overlap==1);
                }
            }
            if(!blocks)continue;
            for(auto& [idx,remap]:hits){
                Record r{idx,loss,{}};
                for(int i=0;i<7;i++){
                    r.value[remap[i]]=local[i];
                    for(int j=i;j<7;j++)for(int s=1;s<=3;s++)r.value[slot(remap[i],remap[j],s)]=local[slot(i,j,s)];
                }
                chunk.insert(r);lengths++;
            }
            if(chunk.size()>=50000)flush();
        }
    }
    flush();cout<<"requested signatures "<<keycount<<" literal presentations "<<lengths<<" locally distinct rows written "<<stored<<endl;
}
