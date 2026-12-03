// Fix the full sixteen-star as well as S. Enumerate its entire twenty-shore,
// including all six or more labelled p-rows already known outside the shore.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
#include "local_extension.hpp"
using Vec=vector<int>;
constexpr int p=1<<17;
bool sf(int a,int b,int c){return (c&(a|b))==(a&b);}
struct Solver{
    Vec K,Sstar,extra,H;array<int,18> degree{};Vec compressed,all;
    vector<array<int,17>> gens;int nodes=0,budget=0,shoreCount=0,hallLoss=0,open=0,attempted=0;
    map<int,int> histogram;
    void setup(const Vec& root,int s){
        K=root;Sstar.clear();extra.clear();degree.fill(0);H.clear();all.clear();++attempted;
        int left=((1<<18)-1)^s;array<int,18> labels{};int n=0;
        for(int r=left;r;r&=r-1)labels[countr_zero(unsigned(r))]=n++;assert(n==14);
        compressed.assign(1<<18,0);for(int t=left;t;t=(t-1)&left)if(popcount(unsigned(t))==4){
            for(int x=t;x;x&=x-1)compressed[t]|=1<<labels[countr_zero(unsigned(x))];
        }
        for(int t:K){
            if(t&s)extra.push_back(t|p);else{Sstar.push_back(t|p);H.push_back(t|p);
                for(int x=t|p;x;x&=x-1)degree[countr_zero(unsigned(x))]++;}
        }
        for(int t=0;t<p;t++)if(!(t&s)&&popcount(unsigned(t))==4
          &&all_of(Sstar.begin(),Sstar.end(),[t](int r){return bool(t&r);}))all.push_back(t);
        nodes=shoreCount=hallLoss=open=0;histogram.clear();
    }
    bool leaf(){
        int tens=0,high=0;for(int d:degree){tens+=d==10;high+=d>=9;}
        if(!tens||high<2)return false;
        ++shoreCount;
        // The two intersecting families P and H admit a matching saturating
        // P-H into H-P. Every subset of P-H must have enough disjoint H rows.
        Vec ne;for(int t:extra){int m=0;for(int j=Sstar.size();j<20;j++)if(!(H[j]&t))m|=1<<(j-Sstar.size());ne.push_back(m);}
        array<int,1<<16> unions;
        unions[0]=0;for(int z=1;z<(1<<int(ne.size()));z++){
            unions[z]=unions[z&(z-1)]|ne[countr_zero(unsigned(z))];
            if(popcount(unsigned(unions[z]))<popcount(unsigned(z))){++hallLoss;return false;}
        }
        vector<unsigned> pack;for(int t:H)pack.push_back(compressed.at(t));int upper=price(pack);histogram[upper]++;
        if(upper>=55){++open;return true;}return false;
    }
    bool search(const Vec& pool,int need){
        if(++nodes>budget)return true;if(!need)return leaf();if(int(pool.size())<need)return false;
        // Degree bounds and the intersecting condition constrain how many
        // further rows can hit each existing shore row, including the p-rows.
        array<int,17> supply{};for(int t:pool)for(int x=t;x;x&=x-1)supply[countr_zero(unsigned(x))]++;
        int high=degree[17]>=9,tens=degree[17]==10,total=0;for(int j=0;j<17;j++){
            supply[j]=min({need,supply[j],10-degree[j]});total+=supply[j];high+=degree[j]+supply[j]>=9;tens+=degree[j]+supply[j]>=10;
        }if(high<2||!tens||total<4*need)return false;
        Vec tight;for(int t:H){int cap=0;t&=p-1;for(int x=t;x;x&=x-1)cap+=supply[countr_zero(unsigned(x))];
            if(cap<need)return false;if(cap==need)tight.push_back(t);}
        for(int i=0;i+need<=int(pool.size());i++){
            int t=pool[i];bool valid=true;for(int r:tight)if(popcount(unsigned(r&t))!=1){valid=false;break;}
            if(!valid)continue;int forbidden=0;for(int x=t;x;x&=x-1){int v=countr_zero(unsigned(x));if(++degree[v]==10)forbidden|=1<<v;}
            if(need==1){H.push_back(t);bool live=leaf();H.pop_back();for(int x=t;x;x&=x-1)--degree[countr_zero(unsigned(x))];if(live)return true;continue;}
            Vec next;for(int j=i+1;j<int(pool.size());j++){
                int z=pool[j];if(!(t&z)||(forbidden&z))continue;bool ok=true;
                for(int r:K)if(sf(r|p,t,z)){ok=false;break;}
                if(ok)for(int r:H)if(sf(r,t,z)){ok=false;break;}
                if(ok)next.push_back(z);
            }
            H.push_back(t);bool live=search(next,need-1);H.pop_back();for(int x=t;x;x&=x-1)--degree[countr_zero(unsigned(x))];
            if(live)return true;
        }return false;
    }
};
int main(int argc,char**argv){
    assert(argc>=5);string dir=argv[1];int k0=stoi(argv[2]),limit=stoi(argv[3]);
    for(int z=4;z<argc;z++){
        int id=stoi(argv[z]);ifstream g(dir+"/group_"+to_string(id)+".txt"),old(dir+"/mate_bound_"+to_string(id)+".txt");
        assert(g&&old);Vec K(16);for(int& t:K)g>>t;int ng;g>>ng;vector<array<int,17>> perm(ng);for(auto& a:perm)for(int& x:a)g>>x;
        map<int,Vec> orbits;set<int> seen;int s,k,u;
        while(old>>s>>k>>u)if(k==k0&&u==20&&!seen.count(s)){
            Vec queue{s};seen.insert(s);for(int j=0;j<int(queue.size());j++)for(auto& a:perm){
                int v=0;for(int t=queue[j];t;t&=t-1)v|=1<<a[countr_zero(unsigned(t))];
                if(seen.insert(v).second)queue.push_back(v);}
            orbits.emplace(s,queue);
        }
        string suffix=to_string(id)+"_"+to_string(k0)+"_"+to_string(limit);ofstream out(dir+"/local_shores_"+suffix+".txt");
        int solved=0,border=0,ext=0;Solver solver;
        for(auto& [s,orbit]:orbits){solver.setup(K,s);solver.budget=limit;
            bool can=solver.search(solver.all,20-k0);int state=can?solver.open?2:1:0;
            cout<<id<<' '<<s<<" k "<<k0<<" orbit "<<orbit.size()<<" state "<<state<<" nodes "<<solver.nodes
                <<" full "<<solver.shoreCount<<" matching "<<solver.hallLoss<<" open "<<solver.open<<endl;
            out<<s<<' '<<state<<' '<<solver.nodes<<' '<<solver.shoreCount<<' '<<solver.hallLoss<<' '<<solver.open<<' '<<orbit.size();
            for(int t:orbit)out<<' '<<t;out<<endl;
            if(!state)solved+=orbit.size();else if(state==1)border+=orbit.size();else ext+=orbit.size();
        }cout<<"result "<<id<<" k "<<k0<<" excluded "<<solved<<" timeouts "<<border<<" unresolved extensions "<<ext<<endl;
    }
}
