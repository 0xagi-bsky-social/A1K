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

bool compatible16(const vector<int>& shape,int coordinate){
    static const auto domains=[](){
        ifstream f("/home/user/Documents/Codex/2026-10-09/https-github-com-openai-math-blob/work/frontier20261202/sixteen/domain55.txt");assert(f);map<vector<int>,int> table;
        int d,mask;while(f>>d>>mask){vector<int> key(d);for(int& z:key)f>>z;assert(table.emplace(key,mask).second);}
        assert(table.size()>20000);return table;
    }();
    vector<int> key=shape;sort(key.begin(),key.end());int used=0;for(int e:key)used|=e;
    int pos=min<int>(coordinate,bit_width(unsigned(used)));
    return (domains.at(key)>>pos)&1;
}

using Triple=array<int,3>;
bool covers(const Triple& x,const Triple& y){return x[0]>=y[0]&&x[1]>=y[1]&&x[2]>=y[2];}
void add(vector<Triple>& dest,const Triple& t){
    for(const auto& v:dest)if(covers(v,t))return;
    erase_if(dest,[&](const auto& v){return covers(t,v);});dest.push_back(t);
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    ifstream in(argv[1]);ofstream out(argv[2]);if(!in||!out)return 3;
    map<vector<int>,int> codes;{ifstream f(argv[3]);assert(f);int id,n;while(f>>id>>n){vector<int> z(n);for(int& q:z)f>>q;codes[z]=id;}}
    map<array<unsigned long long,3>,vector<Triple>> table;
    string line;unsigned long long count=0;int nmodel=0;
    while(getline(in,line)){
        istringstream is(line);int d,r,all=0;is>>d;vector<int> rows;
        while(is>>r){rows.push_back(r);all|=r;}
        int span=bit_width(unsigned(all));if(span>=V||d<6||d>15)continue;
        assert(int(rows.size())==d&&pop(all)==span);
        array<int,V> donation{};int W=0;
        for(int row:rows){int B=3*d;for(int other:rows){int k=pop(row&other);B+=(k==0?3:k==2?-1:0);}
            W+=B;for(int s:verts(row))donation[s]+=B;}
        array<int,V> ids{};for(int q=0;q<span;q++){vector<int> ports;for(int r:rows)if(r>>q&1){array<int,3>a{};int i=0,mark=0;for(int x:verts(r)){int t=0;for(int h:rows)if(h!=r){t+=int((h&r)==(1<<x))+4*int((h&r)==(r^(1<<x)));}a[i++]=t;if(x==q)mark=t;}sort(a.begin(),a.end());int t=d;for(int j:a)t=t*8+j;ports.push_back(8*t+mark);}sort(ports.begin(),ports.end());auto it=codes.find(ports);if(it!=codes.end())ids[q]=it->second;}
        ++nmodel;int n=min(V-1,span+2);
        for(int u=0;u<n;u++)if(compatible16(rows,u))for(int v=0;v<n;v++)if(u!=v&&ids[v]){
            ThirdStars::Slice a,b;int c=0,uv=(1<<u)|(1<<v);
            for(int t:rows){int k=t&uv;if(k==uv)c|=t^uv;
                else if(k==(1<<u))a.add(t^k);else if(k==(1<<v))b.add(t^k);}
            Triple val{W,donation[u],donation[v]};
            add(table[{unsigned(ids[v]),ThirdStars::key(a,b,c),unsigned(d)}],val);
            ++count;
        }
    }
    int kept=0;
    for(auto& [key,values]:table)for(auto v:values){
        out<<key[0]<<' '<<key[1]<<' '<<key[2]<<' '<<v[0]<<' '<<v[1]<<' '<<v[2]<<'\n';++kept;}
    cout<<nmodel<<" physical links, "<<count<<" ordered marks, "<<table.size()<<" signatures/degrees, "<<kept<<" undominated score triples\n";
}
