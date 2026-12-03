// On an actual eighteen-site board, bound all exterior completions of one specified nineteen-neighborhood.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
using M=unsigned;
bool delta(M a,M b,M c){return (a&b)==(a&c)&&(a&c)==(b&c);}
struct Cell {M strip,miss;vector<M> rows;int cap;};
int physical(vector<M> H){
    M support=0;for(auto a:H){support|=a;assert(popcount(a)==4);}
    const M all=(1u<<18)-1;M R=0;
    for(M x=all^support;x&&popcount(R)<4;x&=x-1)R|=x&-x;
    assert(popcount(R)==4&&H.size()==19);
    for(int i=0;i<19;i++)for(int j=0;j<i;j++){assert(H[i]&H[j]);for(int l=0;l<j;l++)assert(!delta(H[i],H[j],H[l]));}
    vector<M> fixed=H;fixed.push_back(R); map<M,vector<M>> avail;
    for(M x=0;x<=all;x++)if(popcount(x)==4&&(x&R)){
        bool valid=true;
        if(x!=R)for(int i=0;valid&&i<int(fixed.size());i++)for(int j=0;valid&&j<i;j++)valid=!delta(x,fixed[i],fixed[j]);
        if(valid)avail[x&support].push_back(x);
    }
    vector<Cell> cells;array<int,18> local{};int zero=0,universal=0;
    for(M h:H)for(M x=h;x;x&=x-1)local[countr_zero(x)]++;
    for(auto&[t,rows]:avail){
        M miss=0;int d=0;for(int j=0;j<19;j++){if(!(t&H[j]))miss|=1u<<j;d+=(H[j]&t)==t;}
        if(!t){zero=rows.size();continue;}
        // Proper coloring of the compatibility graph for all physically possible members in one cell.
        vector<vector<M>> colors;
        for(M x:rows){
            auto join=[&](const vector<M>& c){return all_of(c.begin(),c.end(),[&](M y){
                return any_of(fixed.begin(),fixed.end(),[&](M h){return delta(x,y,h);});});};
            auto it=find_if(colors.begin(),colors.end(),join);
            if(it==colors.end())colors.push_back({x});else it->push_back(x);
        }
        int n=popcount(t);int cap=min<int>({int(colors.size()),1+popcount(miss),(n==1?(d>=9?15:16):n==2?6:2)-d});
        assert(cap>=0);
        if(!miss){universal+=cap;continue;}
        cells.push_back({t,miss,rows,cap});
    }
    universal=min(2,universal);zero=min(zero,20);
    int total=0;for(auto&c:cells)total+=c.cap;
    int bound=19+zero+universal+total;
    for(M h:H){
        for(M g=h;;g=(g-1)&h){
            int v=19+19;bool possible16=false;
            for(M x=g;x;x&=x-1){int c=local[countr_zero(x)];v+=15-c;possible16|=c<=8;}
            v+=possible16;
            int hitUni=0;
            for(auto& [t,z]:avail)if((t&h)&&!(t&g)&&all_of(H.begin(),H.end(),[&](M a){return (a&t)!=0;}))++hitUni;
            v+=min(universal,hitUni);for(auto&c:cells)if((c.strip&h)&&!(c.strip&g))v+=c.cap;
            bound=min(bound,v);if(!g)break;
        }
    }
    auto meet=[](const Cell&a,const Cell&b){return (a.strip&b.strip)||(a.miss&b.miss);};
    vector<int> order(cells.size());iota(order.begin(),order.end(),0);
    sort(order.begin(),order.end(),[&](int a,int b){return cells[a].cap>cells[b].cap;});
    for(int i:order){
        vector<int> picked{i};int seen=cells[i].cap;
        for(int j:order)if(j!=i&&all_of(picked.begin(),picked.end(),[&](int p){return meet(cells[p],cells[j]);})){
            picked.push_back(j);seen+=cells[j].cap;
        }
        bound=min(bound,19+20+universal+total-seen);
    }
    return bound;
}
int main(){string line;int n=0,opened=0;map<int,int> stats;
    while(getline(cin,line)){
        istringstream in(line);string mark;int i;in>>mark>>i;if(mark=="open")in>>i;else if(mark!="witness")continue;
        vector<M> h;M x;while(in>>x)h.push_back(x);int b=physical(h);n++;stats[b]++;if(b>=55){opened++;cout<<line<<'\n';}
    }
    for(auto [v,k]:stats)cout<<"upper "<<v<<" count "<<k<<'\n';
    cout<<"tested "<<n<<" residual "<<opened<<endl;
}
