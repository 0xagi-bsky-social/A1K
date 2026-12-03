// Physical contributions to incidences between the six low and twelve high sites.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Triple=array<int,3>;
int signature(vector<int> es){
    vector<int> comp;
    while(!es.empty()){
        int s=es.back(),n=1;es.pop_back();bool grow=true;
        while(grow){grow=false;for(int i=int(es.size())-1;i>=0;--i)if(es[i]&s){
            s|=es[i];++n;es.erase(es.begin()+i);grow=true;
        }}
        comp.push_back(8*popcount(unsigned(s))+n);
    }
    sort(comp.begin(),comp.end());int k=0;for(int s:comp)k=64*k+s;return k;
}
int main(int argc,char**argv){
    assert(argc==4);ifstream cells(argv[1],ios::binary),all(argv[2]);ofstream file(argv[3]);assert(cells&&all&&file);
    uint8_t c[16];map<pair<int,Triple>,set<Triple>> compatible;
    while(cells.read(reinterpret_cast<char*>(c),16)){
        int ds[4]{};for(int j=0;j<4;++j)for(int m=0;m<16;++m)if(m>>j&1)ds[j]+=c[m];
        array<int,4> order{0,1,2,3};
        do{int x=order[3];if(ds[x]>9)continue;Triple mark{},grade{};
            for(int j=0;j<3;j++){int y=order[j];mark[j]=c[(1<<x)|(1<<y)]+4*c[15^(1<<y)];grade[j]=ds[y];}
            if(*min_element(grade.begin(),grade.end())<14)continue;
            compatible[{ds[x],mark}].insert(grade);
        }while(next_permutation(order.begin(),order.end()));
    }
    set<vector<int>> records;int roots[16]{};string line;
    while(getline(all,line)){
        istringstream in(line);int d;in>>d;if(d<6||d>15||d>9&&d<14)continue;
        int id=roots[d]++;if(d==6&&id!=231)continue;
        vector<int> K;int used=0;for(int e;in>>e;){K.push_back(e);used|=e;}
        int span=bit_width(unsigned(used));assert(span==popcount(unsigned(used)));
        if(span>(d<14?12:17))continue;
        array<int,17> sig{},rows{};
        for(int k=0;k<span;k++){
            vector<int> es;for(int i=0;i<d;i++)if(K[i]>>k&1){es.push_back(K[i]^(1<<k));rows[k]|=1<<i;}
            sig[k]=signature(es);
        }
        int weight=3*d*d;
        for(int e:K)for(int f:K)weight+=(!(e&f)?3:popcount(unsigned(e&f))==2?-1:0);
        if(d>=14){
            // Every one of the six actual low sites is a distinct coordinate of
            // this link (or one of its unused labels). No row contains two.
            auto select=[&](auto&& self,int begin,int picked,int occupied,int code,array<int,6> values)->void{
                if(picked==6){
                    sort(values.begin(),values.end());
                    vector<int> r{d,-1,weight};r.insert(r.end(),values.begin(),values.end());records.insert(move(r));return;
                }
                for(int k=begin;k<=17-(6-picked);k++)if(!(rows[k]&occupied)){
                    values[picked]=sig[k];self(self,k+1,picked+1,occupied|rows[k],code|(1<<k),values);
                }
            };
            select(select,0,0,0,0,{});continue;
        }
        vector<Triple> marks(d),coord(d);
        for(int i=0;i<d;i++){int z=0;
            for(int bits=K[i];bits;bits&=bits-1){
                int b=bits&-bits;coord[i][z]=countr_zero(unsigned(b));int mark=0;
                for(int j=0;j<d;j++)if(i!=j)mark+=int((K[i]&K[j])==b)+4*int((K[i]&K[j])==(K[i]^b));
                marks[i][z++]=mark;
            }
        }
        for(int h=0;h<1<<12;h++)if(popcount(unsigned(h))<=2){
            bool ok=true;
            for(int i=0;i<d&&ok;i++){Triple g{};for(int j=0;j<3;j++)g[j]=15-((h>>coord[i][j])&1);
                ok=compatible[{d,marks[i]}].count(g);}
            if(!ok)continue;
            vector<int> rec{d,popcount(unsigned(h)),weight},lo,hi;
            for(int j=0;j<12;j++)((h>>j&1)?lo:hi).push_back(sig[j]);
            sort(lo.begin(),lo.end());sort(hi.begin(),hi.end());rec.insert(rec.end(),lo.begin(),lo.end());rec.insert(rec.end(),hi.begin(),hi.end());
            records.insert(move(rec));
        }
    }
    for(auto&r:records){for(int a:r)file<<a<<' ';file<<'\n';}
    cout<<"two-ended low/high columns "<<records.size()<<endl;
}
