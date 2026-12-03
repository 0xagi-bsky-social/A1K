// On fourteen sites, decide whether twenty intersecting rows can have a single
// site of degree at least eight, conditional on its complete triple link.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Row=unsigned;
bool flower(Row a,Row b,Row c){return (a&b)==(a&c)&&(a&b)==(b&c);}
int main(int argc,char**argv){
    assert(argc>=4);int d=stoi(argv[2]),budget=stoi(argv[3]),first=argc>4?stoi(argv[4]):0;
    int target=argc>6?stoi(argv[6]):20;
    int limit=argc>7?stoi(argv[7]):7;
    bool enumerate=argc>8&&string(argv[8])=="all";
    ifstream file(argv[1]);assert(file);int id=-1,solved=0,unfinished=0,roots=0;long long nodes=0;
    string line;set<int> selected;
    bool restricted=argc>5&&string(argv[5])!="-";
    if(restricted){ifstream keep(argv[5]);assert(keep);for(int i;keep>>i;)selected.insert(i);}
    while(getline(file,line)){
        istringstream ss(line);int m;ss>>m;if(m!=d)continue;++id;if(id<first||(restricted&&!selected.count(id)))continue;
        vector<Row> star;Row support=0;for(Row e;ss>>e;){support|=e;star.push_back(e);}
        if(bit_width(support)>13)continue;++roots;
        array<int,13> deg{};for(Row e:star)for(int x=0;x<13;x++)deg[x]+=bool(e&(1u<<x));
        if(*max_element(deg.begin(),deg.end())>limit){++solved;continue;}
        // Test the exact 4-transversal condition at the high site.
        vector<Row> rows;for(Row e=1;e<(1u<<13);++e)if(popcount(e)==4&&
            all_of(star.begin(),star.end(),[&](Row f){return bool(e&f);}))rows.push_back(e);
        int n=rows.size(),need=target-d;
        vector<vector<unsigned char>> allowed(n,vector<unsigned char>(n));
        for(int a=0;a<n;a++)for(int b=0;b<a;b++)if((rows[a]&rows[b])&&
            none_of(star.begin(),star.end(),[&](Row f){return flower(rows[a],rows[b],f|(1u<<13));})){
                allowed[a][b]=allowed[b][a]=1;
            }
        int calls=0;bool open=false;vector<int> used;
        auto dfs=[&](auto&& self,vector<int> const& seq,int left)->bool{
            if(left==0){
                cout<<"witness degree "<<d<<" root "<<id<<" rows";for(Row f:star)cout<<' '<<(f|(1u<<13));
                for(int j:used)cout<<' '<<rows[j];cout<<endl;return !enumerate;
            }
            if(int(seq.size())<left)return false;
            if(++calls>budget){open=true;return false;}
            // All further exterior rows intersect each fixed row. Its remaining
            // ordinary incidences are an upper bound on how many can be added.
            array<int,13> available{};for(int k:seq)for(Row r=rows[k];r;r&=r-1)++available[countr_zero(r)];
            array<int,13> cap{};
            for(int x=0;x<13;x++)cap[x]=min(available[x],min(left,limit-deg[x]));
            auto canHit=[&](Row r){
                int sum=0;for(;r;r&=r-1)sum+=cap[countr_zero(r)];
                return sum>=left;
            };
            if(!all_of(star.begin(),star.end(),canHit))return false;
            for(int i:used)if(!canHit(rows[i]))return false;
            // Color the ordinary compatibility graph. A clique can take at most
            // one vertex from each independent color class.
            vector<vector<int>> classes;
            for(int i:seq){
                int j=0;
                while(j<int(classes.size()) && any_of(classes[j].begin(),classes[j].end(),[&](int k){return allowed[i][k];}))++j;
                if(j==int(classes.size()))classes.emplace_back();
                classes[j].push_back(i);
            }
            vector<int> list,colors;for(int j=0;j<int(classes.size());++j)for(int i:classes[j]){
                list.push_back(i);colors.push_back(j+1);
            }
            for(int j=list.size()-1;j>=0 && colors[j]>=left;--j){
                int i=list[j];Row e=rows[i],blocked=0;bool ok=true;
                for(int x=0;x<13;x++){int after=deg[x]+bool(e&(1u<<x));if(after>limit)ok=false;if(after>=limit)blocked|=1u<<x;}
                if(!ok)continue;
                vector<int> next;
                for(int z=0;z<j;z++){
                    int k=list[z];if(!allowed[i][k]||(rows[k]&blocked))continue;
                    if(none_of(used.begin(),used.end(),[&](int f){return flower(e,rows[k],rows[f]);}))next.push_back(k);
                }
                if(int(next.size())<left-1)continue;
                used.push_back(i);for(int x=0;x<13;++x)deg[x]+=bool(e&(1u<<x));
                if(self(self,next,left-1))return true;
                for(int x=0;x<13;++x)deg[x]-=bool(e&(1u<<x));used.pop_back();
                if(open)return false;
            }
            return false;
        };
        vector<int> all;for(int i=0;i<n;i++)all.push_back(i);
        if(dfs(dfs,all,need))return 0;nodes+=calls;if(open){++unfinished;cout<<"unresolved "<<id<<' '<<calls<<endl;}else ++solved;
        if(roots%250==0)cout<<"checked "<<roots<<" id "<<id<<" solved "<<solved<<" open "<<unfinished<<" calls "<<nodes<<endl;
    }
    cout<<"finished degree "<<d<<" eligible roots "<<roots<<" solved "<<solved<<" open "<<unfinished<<" calls "<<nodes<<endl;
}
