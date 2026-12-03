// Project ordinary star shapes onto their possible marked sixteen coordinate at h=0.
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
using namespace std;using Tri=array<int,3>;using Dom=array<int,17>;
int cap(int s){return s<19?0:min(6,s-16);}
struct R{Tri x;int key;};
int main(int argc,char**argv){
    assert(argc==5);ifstream all(argv[1]),wt(argv[2]),nine(argv[3]);ofstream out(argv[4]);
    assert(all&&wt&&nine&&out);
    map<int,vector<Tri>> pat;int d;Tri a,b;
    while(wt>>d>>a[0]>>a[1]>>a[2]>>b[0]>>b[1]>>b[2]){
        if(d<6||d>15||*min_element(b.begin(),b.end())<6)continue;
        int which=3;for(int j=0;j<3;++j){if(b[j]==16)which=j;b[j]=1<<(b[j]-6);}
        pat[4*(512*d+64*a[0]+8*a[1]+a[2])+which].push_back(b);
    }
    set<pair<int,int>> nines;int i,x,n,status;while(nine>>i>>x>>n>>status)nines.emplace(i,x);
    map<int,int> seq;array<int,16> total{},kept{},unresolved{};string line;
    while(getline(all,line)){
        istringstream s(line);s>>d;if(d<6||d>15)continue;int id=seq[d]++;vector<int>K(d);int used=0;
        for(int&r:K){s>>r;used|=r;}int span=bit_width(unsigned(used));if(span>17)continue;
        vector<R> rows;Dom counts{};
        for(int e:K){R r{};int j=0;r.key=d;for(int z=e;z;z&=z-1){int bit=z&-z,v=countr_zero(unsigned(bit));r.x[j++]=v;counts[v]++;
                int tag=0;for(int f:K)if(e!=f)tag+=((e&f)==bit)+4*((e&f)==(e^bit));r.key=8*r.key+tag;}
            rows.push_back(r);}
        for(int p=0;p<min(17,span+1);++p){
            ++total[d];
            array<const vector<Tri>*,15> frames{};
            bool good=true;
            for(int j=0;j<d;++j){auto const&r=rows[j];int where=find(r.x.begin(),r.x.end(),p)-r.x.begin();
                frames[j]=&pat[4*r.key+where];if(frames[j]->empty()){good=false;break;}}
            if(!good)continue;
            Dom initial{};for(int k=0;k<17;++k)for(int v=6;v<=16;++v)
                if((v==16)==(k==p)&&counts[k]<=cap(v+d))initial[k]|=1<<(v-6);
            int budget=32;
            auto visit=[&](auto&&self,Dom c)->bool{
                if(--budget<0)return true;bool changed;
                do{
                    changed=false;int lo=0,hi=0,goal=220-d-6*17;
                    for(int m:c){if(!m)return false;lo+=countr_zero(unsigned(m));hi+=bit_width(unsigned(m))-1;}
                    if(lo>goal||hi<goal)return false;
                    
                    auto limit=[&](int j,int v){int x=c[j]&v;changed|=c[j]!=x;return c[j]=x;};
                    for(int j=0;j<17;++j){int a=countr_zero(unsigned(c[j])),b=bit_width(unsigned(c[j]))-1,v=0;
                        for(int k=a;k<=b;++k)if(lo-a+k<=goal&&hi-b+k>=goal)v|=1<<k;if(!limit(j,v))return false;}
                    for(int j=0;j<d;++j){Tri mask{};auto const& x=rows[j].x;for(auto& a:*frames[j]){
                        if((a[0]&c[x[0]])&&(a[1]&c[x[1]])&&(a[2]&c[x[2]]))for(int k=0;k<3;++k)mask[k]|=a[k];}
                        for(int k=0;k<3;++k)if(!limit(x[k],mask[k]))return false;}
                }while(changed);
                int idx=-1;for(int j=0;j<17;++j)if(counts[j]&&popcount(unsigned(c[j]))>1)
                    if(idx<0||make_pair(popcount(unsigned(c[j])),-counts[j])<make_pair(popcount(unsigned(c[idx])),-counts[idx]))idx=j;
                if(idx<0)return true;
                for(int z=c[idx];z;z&=z-1){Dom child=c;child[idx]=z&-z;if(self(self,child))return true;}return false;
            };
            if(visit(visit,initial)){out<<d<<' '<<id<<' '<<p<<' '<<(budget<0)<<'\n';++kept[d];unresolved[d]+=budget<0;}
        }
    }
    for(d=6;d<=15;++d)cout<<d<<" tested "<<total[d]<<" retained "<<kept[d]<<" including budget overapproximations "<<unresolved[d]<<endl;
}
