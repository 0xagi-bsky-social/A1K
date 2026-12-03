// Ordinary upper bound for extending a fixed twenty-row disjoint neighborhood in F55.
#include <algorithm>
#include <bit>
#include <array>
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
    unsigned completed=0;map<int,int> histogram;int open=0;bool certified=false;bool gate=argc>2;
    while(getline(in,l)){
        if(l.starts_with("witnesses ")){
            string label;int all,closed,unresolved,finished;
            istringstream src(l);src>>label>>all>>label>>closed>>label>>unresolved>>label>>finished;
            if(finished){assert(unresolved==int(completed));certified=true;}
        }
        if(!l.starts_with("open "))continue;
        unsigned original,serial,firstBound;string word;istringstream s(l);s>>word>>original>>serial>>firstBound;
        vector<Mask> family;Mask r,support=0;while(s>>r){family.push_back(r);support|=r;}
        assert(family.size()==20);++completed;
        if(gate&&completed%100000==0)cout<<"processed "<<completed-1<<" open "<<open<<endl;
        // Generate all forbidden traces of size at most three by extending
        // the common intersection with points outside the union of a fixed pair.
        static array<unsigned,1u<<14> forbidden{};
        static unsigned epoch=0;++epoch;
        array<Mask,14> column{};
        for(int i=0;i<20;i++)for(Mask z=family[i];z;z&=z-1)column[countr_zero(z)]|=1u<<i;
        for(int i=0;i<20;i++)for(int j=0;j<i;j++){
            Mask both=family[i]&family[j],outer=support&~(family[i]|family[j]);
            assert(both);int order=popcount(both);forbidden[both]=epoch;
            if(order<3)for(Mask one=outer;one;one&=one-1){
                Mask t=both|(one&-one);forbidden[t]=epoch;
                if(order==1)for(Mask two=one&(one-1);two;two&=two-1)forbidden[t|(two&-two)]=epoch;
            }
        }
        vector<Trace> traces;
        auto append=[&](Mask t,int size,Mask present,Mask common){
            if(forbidden[t]==epoch)return;
            Mask missed=((1u<<20)-1)^present;
            if(!missed)return;
            int contained=popcount(common);
            int maxDegree= size==1?16 : size==2?6:2;
            int residual= size==1?(contained?10:20) : size==2?(contained?3:6) : (contained?1:2);
            int limit=min({popcount(missed),maxDegree-contained,residual});
            if(limit>0)traces.push_back({t,missed,limit});
        };
        for(Mask z=support;z;z&=z-1){
            Mask u=z&-z,A=column[countr_zero(u)];append(u,1,A,A);
            for(Mask y=z&(z-1);y;y&=y-1){
                Mask v=y&-y,B=column[countr_zero(v)];append(u|v,2,A|B,A&B);
                for(Mask x=y&(y-1);x;x&=x-1){
                    Mask w=x&-x,C=column[countr_zero(w)];append(u|v|w,3,A|B|C,A&B&C);
                }
            }
        }
        int cap=firstBound;
        for(Mask h:family){
            vector<pair<Mask,int>> fibre;
            for(Mask u=h;u;u=(u-1)&h){
                int n=popcount(u);if(n>3)continue;
                int remaining=n==1?10:n==2?3:1;
                for(Mask f:family)if((f&h)==u)--remaining;
                assert(remaining>=0);
                int volume=0;for(auto t:traces)if((t.sites&h)==u)volume+=t.limit;
                fibre.emplace_back(u,min(remaining,volume));
            }
            for(Mask claimed=h;;claimed=(claimed-1)&h){
                int bound=40;
                for(Mask z=claimed;z;z&=z-1)bound+=16-popcount(column[countr_zero(z)]);
                for(auto [u,volume]:fibre)if(!(u&claimed))bound+=volume;
                cap=min(cap,bound);
                if(cap<=54||claimed==0)break;
            }
            if(cap<=54)break;
        }
        histogram[cap]++;
        if(cap>=55){++open;cout<<"open "<<original<<' '<<serial<<' '<<cap;for(Mask e:family)cout<<' '<<e;cout<<'\n';}
    }
    for(auto [upper,count]:histogram)cout<<"upper "<<upper<<" count "<<count<<'\n';
    cout<<"witnesses "<<completed<<" closed "<<completed-open<<" open "<<open<<" finished_input "<<certified<<endl;
}
