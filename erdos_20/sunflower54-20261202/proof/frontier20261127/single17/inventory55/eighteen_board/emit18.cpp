// Preserve simultaneous upper bounds on one full point weight and its donations
// to the two distinguished neighbouring stars, on each two-mark projection.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
constexpr int V=18;
int pop(int s){return popcount(unsigned(s));}
vector<int> verts(int s){vector<int> v;for(;s;s&=s-1)v.push_back(countr_zero(unsigned(s)));return v;}
struct Template{int d,span;vector<int> f;};
#include "third_star.hpp"

bool countClique(const vector<int>& adj,unsigned m,int k){
    if(!k)return true;
    while(popcount(m)>=k){unsigned bit=m&-m;m^=bit;
        if(countClique(adj,m&adj[countr_zero(bit)],k-1))return true;}
    return false;
}
bool compatible17(const vector<int>& family,int center){
    int d=family.size();vector<int> adj(d);
    for(int i=0;i<d;i++){int weight=0;
        for(int j=0;j<d;j++)if(i!=j){int t=popcount((unsigned)(family[i]&family[j]));weight+=t;if(t)adj[i]|=1<<j;}
        if(weight>2*d-11+3*int(bool(family[i]>>center&1)))return false;
    }
    bool touched=false;for(int t:family)touched|=bool(t>>center&1);
    return !countClique(adj,(1u<<d)-1,touched?9:8);
}

using Triple=array<int,3>;
bool covers(const Triple& x,const Triple& y){return x[0]>=y[0]&&x[1]>=y[1]&&x[2]>=y[2];}
void add(vector<Triple>& dest,const Triple& t){
    for(const auto& v:dest)if(covers(v,t))return;
    erase_if(dest,[&](const auto& v){return covers(t,v);});dest.push_back(t);
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
    map<array<unsigned long long,3>,vector<Triple>> table;
    string line;unsigned long long count=0;int nmodel=0;
    while(getline(in,line)){
        istringstream is(line);int d,r,all=0;is>>d;vector<int> rows;
        while(is>>r){rows.push_back(r);all|=r;}
        int span=bit_width(unsigned(all));if(span>=V||d<8||d>14)continue;
        assert(int(rows.size())==d&&pop(all)==span);
        array<int,V> donation{};int W=0;
        for(int row:rows){int B=3*d;for(int other:rows){int k=pop(row&other);B+=(k==0?3:k==2?-1:0);}
            W+=B;for(int s:verts(row))donation[s]+=B;}
        ++nmodel;int n=min(V-1,span+2);
        for(int u=0;u<n;u++)if(compatible17(rows,u))for(int v=0;v<n;v++)if(u!=v){
            ThirdStars::Slice a,b;int c=0,uv=(1<<u)|(1<<v);
            for(int t:rows){int k=t&uv;if(k==uv)c|=t^uv;
                else if(k==(1<<u))a.add(t^k);else if(k==(1<<v))b.add(t^k);}
            Triple val{W,donation[u],donation[v]};
            add(table[{0,ThirdStars::key(a,b,c),unsigned(d)}],val);
            add(table[{1,ThirdStars::partial(a,b,c,c),unsigned(d)}],val);++count;
        }
    }
    int kept=0;
    for(auto& [key,values]:table)for(auto v:values){
        out<<key[0]<<' '<<key[1]<<' '<<key[2]<<' '<<v[0]<<' '<<v[1]<<' '<<v[2]<<'\n';++kept;}
    cout<<nmodel<<" physical links, "<<count<<" ordered marks, "<<table.size()<<" signatures/degrees, "<<kept<<" undominated score triples\n";
}
