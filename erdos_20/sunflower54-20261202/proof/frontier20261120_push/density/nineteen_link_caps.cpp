#include "shore_cap_map.hpp"
#include <iostream>
#include <set>
using namespace std;
using Mask=unsigned;
int main(int argc,char**argv){
    if(argc<2||argc>3)return 2;
    int minimum=argc==3?stoi(argv[2]):7;if(minimum<2||minimum>7)return 6;
    auto root=filesystem::path(argv[1]);
    array<vector<vector<Mask>>,17> catalog;
    array<map<vector<int>,int>,17> caps;
    array<vector<pair<int,vector<int>>>,17> classes;
    for(int d=minimum;d<=16;d++){
        ifstream file(d<=9?root/("all_low_"+to_string(d)+".txt"):root.parent_path()/"stars"/("eligible_"+to_string(d)+".txt"));
        if(!file)return 3;
        int i=-1;string line;
        while(getline(file,line)){
            i++;stringstream input(line);Mask a;vector<Mask> f;
            while(input>>a)f.push_back(a);if(int(f.size())!=d)return 4;
            if(d==9&&all_of(f.begin(),f.end(),[&](Mask x){return all_of(f.begin(),f.end(),[&](Mask y){return bool(x&y);});}))continue;
            int span=bit_width(*max_element(f.begin(),f.end()));
            if(span>16)continue;
            catalog[d].push_back(f);
            if(span<=12){auto key=shore_key(f);caps[d][key]=d;classes[d].emplace_back(i,key);}
        }
    }
    for(int d=minimum+1;d<=16;d++)for(auto& f:catalog[d]){
        int span=bit_width(*max_element(f.begin(),f.end()));
        Mask full=(1u<<d)-1;array<Mask,16> at{};
        for(int j=0;j<d;j++)for(Mask z=f[j];z;z&=z-1)at[countr_zero(z)]|=1u<<j;
        set<Mask> seen;
        for(int i=0;i<13;i++)for(int j=i+1;j<14;j++)for(int q=j+1;q<15;q++)for(int l=q+1;l<16;l++){
            Mask r=(1u<<i)|(1u<<j)|(1u<<q)|(1u<<l),outside=r>>span;
            if(outside!=((1u<<popcount(outside))-1))continue;
            Mask sub=full^(at[i]|at[j]|at[q]|at[l]);int h=popcount(sub);
            if(h==d||h<minimum||!seen.insert(sub).second)continue;
            vector<Mask> g;for(Mask z=sub;z;z&=z-1)g.push_back(f[countr_zero(z)]);
            auto it=caps[h].find(shore_key(g));if(it==caps[h].end())return 5;
            it->second=max(it->second,d);
        }
    }
    for(int h=minimum;h<=16;h++)for(auto& [i,key]:classes[h])cout<<h<<' '<<i<<' '<<caps[h].at(key)<<'\n';
}
