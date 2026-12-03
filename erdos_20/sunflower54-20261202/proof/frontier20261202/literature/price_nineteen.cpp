// Necessary extension bounds for an actual nineteen-row disjoint neighborhood.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
struct Trace{Mask t,missed;int cap;};
int main(int argc,char**argv){
    const int memberDegree=argc>1?stoi(argv[1]):16;
    const int graphDegree=argc>2?stoi(argv[2]):20;
    constexpr int n=19,alpha=20;
    int seen=0,open=0;string line;bool done=false;
    while(getline(cin,line)){
        if(line.starts_with("degree ")){done=true;assert(stoi(line.substr(line.rfind(' ')+1))==seen);}
        if(!line.starts_with("witness "))continue;
        ++seen;istringstream in(line);string label;int id;in>>label>>id;
        vector<Mask> H;Mask row,S=0;array<Mask,14> columns{};
        while(in>>row){for(int j=0;j<14;j++)if(row&(1u<<j))columns[j]|=1u<<H.size();H.push_back(row);S|=row;}
        assert(H.size()==n&&S<(1u<<14));
        static array<unsigned,1u<<14> bad{};static unsigned epoch=0;++epoch;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            Mask core=H[i]&H[j],other=S&~(H[i]|H[j]);assert(core);bad[core]=epoch;
            const int k=popcount(core);
            if(k<=2)for(Mask a=other;a;a&=a-1){
                Mask s1=core|(a&-a);bad[s1]=epoch;
                if(k==1)for(Mask b=a&(a-1);b;b&=b-1)bad[s1|(b&-b)]=epoch;
            }
        }
        vector<Trace> traces;int universals=0;
        auto add=[&](Mask t,int k,Mask touched,Mask contain){
            if(bad[t]==epoch)return;
            Mask missed=((1u<<n)-1)^touched;
            const int c=popcount(contain);
            int cap=min({alpha-n+popcount(missed),(k==1?memberDegree:k==2?6:2)-c,
                        k==1?(c?10:20):k==2?(c?3:6):(c?1:2)});
            if(cap<=0)return;
            if(!missed)++universals;
            traces.push_back({t,missed,cap});
        };
        for(Mask a=S;a;a&=a-1){
            Mask x=a&-a,A=columns[countr_zero(a)];add(x,1,A,A);
            for(Mask b=a&(a-1);b;b&=b-1){
                Mask y=b&-b,B=columns[countr_zero(b)];add(x|y,2,A|B,A&B);
                for(Mask c=b&(b-1);c;c&=c-1){
                    Mask z=c&-c,C=columns[countr_zero(c)];add(x|y|z,3,A|B|C,A&B&C);
                }
            }
        }
        int upper=55;
        for(Mask h:H){
            for(Mask C=h;;C=(C-1)&h){
                int quota=n+graphDegree;
                for(Mask p=C;p;p&=p-1)quota+=memberDegree-popcount(columns[countr_zero(p)]);
                int uni=0;
                for(auto a:traces)if((a.t&h)&&!(a.t&C)){
                    if(a.missed)quota+=a.cap;else ++uni;
                }
                upper=min(upper,quota+min(uni,2));if(upper<55||!C)break;
            }
            if(upper<55)break;
        }
        if(upper>=55){
            traces.erase(remove_if(traces.begin(),traces.end(),[](auto a){return !a.missed;}),traces.end());
            int total=0;for(auto t:traces)total+=t.cap;
            upper=min(upper,n+alpha+min(2,universals)+total);
            auto meet=[](Trace a,Trace b){return bool((a.t&b.t)||(a.missed&b.missed));};
            vector<int> scores;for(auto a:traces){int val=0;for(auto b:traces)if(meet(a,b))val+=b.cap;scores.push_back(val);}
            for(unsigned i=0;i<traces.size()&&upper>=55;i++)for(int sortKey=0;sortKey<2&&upper>=55;sortKey++){
                vector<int> domain;
                for(unsigned j=0;j<traces.size();j++)if(i!=j&&meet(traces[i],traces[j]))domain.push_back(j);
                sort(domain.begin(),domain.end(),[&](int a,int b){
                    if(sortKey==0)return pair(scores[a],traces[a].cap)>pair(scores[b],traces[b].cap);
                    return pair(traces[a].cap,scores[a])>pair(traces[b].cap,scores[b]);
                });
                vector<unsigned> chosen{i};int used=traces[i].cap;
                for(int j:domain)if(all_of(chosen.begin(),chosen.end(),[&](int k){return meet(traces[j],traces[k]);})){
                    chosen.push_back(j);used+=traces[j].cap;
                }
                upper=min(upper,n+alpha+min(2,universals)+total-used);
            }
        }
        if(upper>=55){++open;cout<<"open "<<seen<<' '<<id;for(Mask h:H)cout<<' '<<h;cout<<'\n';}
    }
    cout<<"witnesses "<<seen<<" closed "<<seen-open<<" open "<<open<<" finished_input "<<done<<endl;
}
