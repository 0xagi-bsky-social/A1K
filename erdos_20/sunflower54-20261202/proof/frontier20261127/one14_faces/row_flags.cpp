// For an oriented row (i ; j,k,l), the three colors describe the complete
// graphs H_ij, H_ik, H_il, marking the other two row sites in increasing order.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
struct Graph {
    vector<pair<int,int>> edges;
    array<int,17> degree{};
};
// Canonical graph string specialized to maximum-degree-two disjoint paths
// and cycles, with the two ordered marks colored 1 and 2.
vector<int> canon(const Graph& g,int a,int b){
    array<vector<int>,17> nb{};
    for(auto [x,y]:g.edges){nb[x].push_back(y);nb[y].push_back(x);}
    vector<vector<int>> pieces;unsigned seen=0;
    for(int x=0;x<17;x++)if(!(seen>>x&1)&&(!nb[x].empty()||x==a||x==b)){
        vector<int> component{x};seen|=1<<x;
        for(size_t j=0;j<component.size();j++)for(int t:nb[component[j]])if(!(seen>>t&1)){component.push_back(t);seen|=1<<t;}
        bool cyclic=all_of(component.begin(),component.end(),[&](int t){return nb[t].size()==2;});
        vector<int> best;
        for(int s:component)if(cyclic||nb[s].size()<=1){
            vector<int> starts=nb[s];if(starts.empty())starts.push_back(-1);
            for(int next:starts){
                vector<int> seq{cyclic?4:3};int prev=-1,cur=s;
                for(size_t k=0;k<component.size();k++){
                    seq.push_back((cur==a)+2*(cur==b));
                    if(k+1==component.size())break;
                    if(k){next=nb[cur][0]==prev?nb[cur].at(1):nb[cur][0];}
                    prev=cur;cur=next;
                }
                if(best.empty()||seq<best)best=seq;
            }
        }
        assert(!best.empty());pieces.push_back(best);
    }
    sort(pieces.begin(),pieces.end());vector<int> sig;
    for(const auto& part:pieces){sig.push_back(part.size());sig.insert(sig.end(),part.begin(),part.end());}
    return sig;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;
    ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
    map<vector<int>,int> colors;array<int,15> ids{};string line;
    size_t total=0;
    while(getline(in,line)){
        istringstream row(line);int d,t;row>>d;if(d<1||d>14)continue;
        int id=ids[d]++;vector<int> f;unsigned support=0;
        while(row>>t){f.push_back(t);support|=t;}
        if(bit_width(support)>17)continue;
        assert(int(f.size())==d);
        array<Graph,17> graphs;
        for(int r:f)for(int marks=r;marks;marks&=marks-1){
            int i=countr_zero(unsigned(marks)),e=r^(1<<i);
            int x=countr_zero(unsigned(e)),y=bit_width(unsigned(e))-1;
            auto& g=graphs[i];g.edges.push_back({x,y});g.degree[x]++;g.degree[y]++;
            assert(g.degree[x]<=2&&g.degree[y]<=2);
        }
        int W=0;vector<int>B;
        for(int r:f){
            int v=6*d;
            for(int marks=r;marks;marks&=marks-1){
                int i=countr_zero(unsigned(marks));
                v-=3*int(graphs[i].edges.size());
                for(int rest=r&~((2<<i)-1);rest;rest&=rest-1)v+=2*graphs[i].degree[countr_zero(unsigned(rest))];
            }
            B.push_back(v);W+=v;
        }
        out<<d<<' '<<id<<' '<<W<<' '<<bit_width(support);
        for(size_t j=0;j<f.size();j++){
            array<int,3> marks;int n=0;for(int m=f[j];m;m&=m-1)marks[n++]=countr_zero(unsigned(m));
            assert(n==3);out<<' '<<f[j]<<' '<<B[j];
            do{
                for(int i=0;i<3;i++){
                    int a=marks[i==0?1:0],b=marks[i==2?1:2];
                    auto sig=canon(graphs[marks[i]],a,b);
                    auto [it,inserted]=colors.try_emplace(sig,colors.size());
                    out<<' '<<it->second;
                }
            }while(next_permutation(marks.begin(),marks.end()));
        }
        out<<'\n';++total;
    }
    cout<<"actual links "<<total<<" exact ordered marked-graph classes "<<colors.size()<<endl;
}
