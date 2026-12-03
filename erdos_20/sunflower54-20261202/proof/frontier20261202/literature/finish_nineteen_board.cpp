// Exact finite exterior search on seventeen sites, for first-stage open nineteen-neighborhoods.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Row=unsigned;
bool sunflower(Row x,Row y,Row z){return (x&y)==(y&z)&&(x&y)==(x&z);}
int main(int argc,char**argv){
    const unsigned long long budget=argc>1?stoull(argv[1]):100000;
    const int shoreSize=argc>2?stoi(argv[2]):19;
    const int disjointCap=argc>3?stoi(argv[3]):19;
    const int pointCap=argc>4?stoi(argv[4]):14;
    const int ambient=argc>5?stoi(argv[5]):17;
    assert(ambient>=17&&ambient<=18&&shoreSize>=18&&shoreSize<=19);
    string line;int total=0,unresolved=0,found=0;
    while(getline(cin,line)){
        if(!line.starts_with("open "))continue;
        istringstream in(line);string mark;int seq,id;in>>mark>>seq>>id;
        vector<Row> H;Row h,S=0;while(in>>h){H.push_back(h);S|=h;}assert(int(H.size())==shoreSize);
        vector<int> indices;for(Row z=S;z;z&=z-1)indices.push_back(countr_zero(z));
        const int s=indices.size();assert(s<=ambient-4);
        for(Row& r:H){Row t=0;for(int i=0;i<s;i++)if(r&(1u<<indices[i]))t|=1u<<i;r=t;}
        const Row R=15u<<s;vector<Row> chosen=H;chosen.push_back(R);
        const int fixed=chosen.size();
        array<int,18> degree{};vector<int> gap(fixed,disjointCap);
        for(size_t i=0;i<chosen.size();i++){
            for(Row z=chosen[i];z;z&=z-1)++degree[countr_zero(z)];
            for(Row e:chosen)gap[i]-=!(chosen[i]&e);
        }
        vector<Row> domain;
        for(Row e=1;e<(1u<<ambient);e++){
            if(popcount(e)!=4||!(e&R)||e==R)continue;
            bool valid=true;for(Row z=e;z;z&=z-1)if(degree[countr_zero(z)]>=pointCap)valid=false;
            for(size_t i=0;valid&&i<chosen.size();i++)
                for(size_t j=0;valid&&j<i;j++)valid=!sunflower(e,chosen[i],chosen[j]);
            if(valid)domain.push_back(e);
        }
        vector<vector<bool>> meet(domain.size(),vector<bool>(domain.size()));
        for(size_t i=0;i<domain.size();i++)for(size_t j=0;j<i;j++)
            meet[i][j]=meet[j][i]=none_of(chosen.begin(),chosen.end(),[&](Row a){return sunflower(a,domain[i],domain[j]);});
        vector<int> start;for(int i=0;i<int(domain.size());i++)start.push_back(i);
        vector<int> valency(domain.size());
        for(unsigned i=0;i<domain.size();i++)valency[i]=count(meet[i].begin(),meet[i].end(),true);
        sort(start.begin(),start.end(),[&](int i,int j){return valency[i]>valency[j];});
        unsigned long long calls=0;bool limit=false,witness=false;
        auto search=[&](auto&& self,vector<int> const& avail,int need)->void{
            if(limit||witness)return;
            if(!need){witness=true;return;}
            if(budget&&++calls>budget){limit=true;return;}
            if(int(avail.size())<need)return;
            array<int,18> supply{};
            for(int q:avail)for(Row z=domain[q];z;z&=z-1)++supply[countr_zero(z)];
            int slots=0;for(int i=0;i<ambient;i++)slots+=min({pointCap-degree[i],supply[i],need});
            if(slots<4*need)return;
            for(size_t k=0;k<chosen.size();k++){
                int hit=0;for(int q:avail)hit+=bool(chosen[k]&domain[q]);
                if(hit+gap[k]<need)return;
            }
            vector<vector<int>> colors;
            for(int q:avail){
                unsigned c=0;
                while(c<colors.size()&&any_of(colors[c].begin(),colors[c].end(),[&](int v){return meet[q][v];}))++c;
                if(c==colors.size())colors.emplace_back();
                colors[c].push_back(q);
            }
            if(int(colors.size())<need)return;
            vector<int> order,bound;
            for(unsigned c=0;c<colors.size();c++)for(int q:colors[c]){order.push_back(q);bound.push_back(c+1);}
            for(int k=int(order.size())-1;k>=0&&!limit&&!witness;k--){
                if(bound[k]<need)break;
                const int q=order[k];Row e=domain[q];bool okay=true;
                for(Row z=e;z;z&=z-1)if(degree[countr_zero(z)]==pointCap)okay=false;
                int residual=disjointCap;for(size_t j=0;j<chosen.size();j++)if(!(e&chosen[j])){--residual;if(!gap[j])okay=false;}
                if(!okay||residual<0)continue;
                Row saturated=0;
                for(Row z=e;z;z&=z-1)if(degree[countr_zero(z)]+1==pointCap)saturated|=z&-z;
                vector<Row> compulsory;
                for(size_t a=0;a<chosen.size();a++)if(gap[a]==int(!(e&chosen[a])))compulsory.push_back(chosen[a]);
                if(!residual)compulsory.push_back(e);
                vector<int> next;for(int j=0;j<k;j++){
                    int v=order[j];if(!meet[q][v])continue;
                    if((domain[v]&saturated)||any_of(compulsory.begin(),compulsory.end(),[&](Row h){return !(h&domain[v]);}))continue;
                    bool legal=true;
                    for(size_t a=fixed;a<chosen.size();a++)if(sunflower(e,domain[v],chosen[a])){legal=false;break;}
                    if(legal)next.push_back(v);
                }
                for(size_t j=0;j<chosen.size();j++)gap[j]-=!(e&chosen[j]);
                for(Row z=e;z;z&=z-1)++degree[countr_zero(z)];
                chosen.push_back(e);gap.push_back(residual);self(self,next,need-1);
                if(witness)return;
                gap.pop_back();chosen.pop_back();
                for(Row z=e;z;z&=z-1)--degree[countr_zero(z)];
                for(size_t j=0;j<chosen.size();j++)gap[j]+=!(e&chosen[j]);
            }
        };
        search(search,start,55-fixed);++total;
        if(witness){++found;cout<<"witness55 "<<id;for(Row e:chosen)cout<<' '<<e;cout<<endl;}
        else if(limit){++unresolved;cout<<line<<'\n';}
    }
    cout<<"inputs "<<total<<" closed "<<total-found-unresolved<<" budget_open "<<unresolved<<" actual_witness "<<found<<endl;
}
