// Ordinary upper bound for extending a fixed twenty-row disjoint neighborhood in F55.
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
struct Trace{Mask sites,missed;int limit;};
int main(int argc,char**argv){
    assert(argc>=2);ifstream in(argv[1]);assert(in);string l;
    unsigned completed=0;map<int,int> histogram;int open=0;bool certified=false;
    while(getline(in,l)){
        if(l.starts_with("degree ")){certified=true;int expected=stoi(l.substr(l.rfind(' ')+1));assert(expected==int(completed));}
        if(!l.starts_with("witness "))continue;
        unsigned serial;string word;istringstream s(l);s>>word>>serial;
        vector<Mask> family;Mask r,support=0;while(s>>r){family.push_back(r);support|=r;}
        assert(family.size()==20);++completed;
        vector<pair<Mask,Mask>> blockers;for(int i=0;i<20;i++)for(int j=0;j<i;j++)
            blockers.emplace_back(family[i]&family[j],family[i]^family[j]);
        vector<Trace> traces;
        for(Mask t=support;t;t=(t-1)&support){
            int size=popcount(t);if(size>=4)continue;
            Mask missed=0;int contained=0;
            for(int i=0;i<20;i++){
                if(!(family[i]&t))missed|=1u<<i;
                if((family[i]&t)==t)++contained;
            }
            if(!missed)continue;
            bool valid=none_of(blockers.begin(),blockers.end(),[&](auto z){return (t&z.first)==z.first&&!(t&z.second);});
            if(!valid)continue;
            int maxDegree= size==1?16 : size==2?6:2;
            int residual= size==1?(contained?10:20) : size==2?(contained?3:6) : (contained?1:2);
            int limit=min({popcount(missed),maxDegree-contained,residual});
            if(limit>0)traces.push_back({t,missed,limit});
        }
        // The empty-trace outsiders intersect one another and every positive-trace
        // outsider (it misses at least one core member). Inside a pairwise-compatible
        // trace group all outsiders intersect; together with the empty traces they
        // therefore occupy at most twenty rows.
        vector<vector<bool>> meet(traces.size(),vector<bool>(traces.size()));
        vector<int> score(traces.size());
        int total=0;
        for(unsigned i=0;i<traces.size();i++){
            total+=traces[i].limit;
            for(unsigned j=0;j<traces.size();j++){
                meet[i][j]=(traces[i].sites&traces[j].sites)||(traces[i].missed&traces[j].missed);
                if(meet[i][j])score[i]+=traces[j].limit;
            }
        }
        int cap=40+total;
        for(unsigned first=0;first<traces.size();first++)for(int order=0;order<2;order++){
            vector<unsigned> available;for(unsigned j=0;j<traces.size();j++)if(j!=first&&meet[j][first])available.push_back(j);
            sort(available.begin(),available.end(),[&](int a,int b){
                if(order==0)return pair(score[a],traces[a].limit)>pair(score[b],traces[b].limit);
                return pair(traces[a].limit,score[a])>pair(traces[b].limit,score[b]);
            });
            vector<unsigned> picked{first};int packed=traces[first].limit;
            for(unsigned j:available)if(all_of(picked.begin(),picked.end(),[&](unsigned k){return meet[j][k];})){
                picked.push_back(j);packed+=traces[j].limit;
            }
            cap=min(cap,40+total-packed);
        }
        histogram[cap]++;
        if(cap>=55){++open;cout<<"open "<<completed<<' '<<serial<<' '<<cap;for(Mask e:family)cout<<' '<<e;cout<<'\n';}
    }
    for(auto [upper,count]:histogram)cout<<"upper "<<upper<<" count "<<count<<'\n';
    cout<<"witnesses "<<completed<<" closed "<<completed-open<<" open "<<open<<" finished_input "<<certified<<endl;
}
