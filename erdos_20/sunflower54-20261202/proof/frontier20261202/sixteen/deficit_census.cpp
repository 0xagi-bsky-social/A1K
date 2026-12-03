// For each center type and marked high site, price its rows by their compulsory mate deficits.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Key=array<int,5>;
int main(int argc,char** argv){
    assert(argc==5);ifstream cf(argv[1],ios::binary),df(argv[2]),cat(argv[3]);ofstream out(argv[4]);assert(cf&&df&&cat&&out);
    array<unsigned char,16>c;map<Key,int>bestG;
    while(cf.read(reinterpret_cast<char*>(c.data()),16)){
        int d[4]{},co[4][4]{};bool good=true;
        for(int m=0;m<16;m++)for(int x=0;x<4;x++)if(m&(1<<x)){
            d[x]+=c[m];for(int y=0;y<x;y++)if(m&(1<<y))co[x][y]+=c[m];}
        for(int j=0;j<4;j++){
            int h=2*c[0];for(int k=0;k<4;k++)if(k!=j)h+=c[1<<k];
            if(h>60 || (d[j]<=7&&h>59) || d[j]<6 || d[j]>16)good=false;
            for(int k=0;k<j;k++)if(d[j]+d[k]<max(19,16+co[j][k]))good=false;
        }
        if(!good || count(d,d+4,16)>1)continue;
        array<int,4>pi{0,1,2,3};do{
            int t[3],high=-1;
            for(int j=0;j<3;j++){
                int a=1<<pi[0],b=1<<pi[j+1];t[j]=c[a|b]+4*c[15^b];if(d[pi[j+1]]==16)high=j;
            }
            auto& v=bestG[{d[pi[0]],t[0],t[1],t[2],high}];v=max(v,int(c[0]));
        }while(next_permutation(pi.begin(),pi.end()));
    }
    map<pair<int,int>,array<int,3>> catalog;map<int,int> id;string line;
    while(getline(cat,line)){
        istringstream r(line);int d;r>>d;if(d!=16)continue;int ix=id[d]++;vector<int> rows(d);
        for(auto& e:rows)r>>e;
        int W=0,total=0;
        for(int e:rows){
            int B=3*d;array<int,3>t{};
            for(int f:rows){int x=f&e;B+=x==0?3:popcount(unsigned(x))==2?-1:0;int j=0;
                for(int z=e;z;z&=z-1){int a=z&-z;t[j++]+=(x==a)+4*(x==(e^a));}}
            auto it=bestG.find({d,t[0],t[1],t[2],-1});assert(it!=bestG.end());
            total+=20-it->second;W+=B;
        }
        out<<d<<' '<<ix<<" -1 "<<W<<' '<<total<<'\n';
    }
    id.clear();
    while(getline(df,line)){
        istringstream r(line);int d,mask;r>>d>>mask;int ix=id[d]++,span=0;vector<int>rows(d);for(auto& e:rows){r>>e;span|=e;}
        span=bit_width(unsigned(span));if(!mask)continue;
        for(int p=0;p<min(17,span+1);p++)if(mask>>p&1){
            int total=0,W=0;bool good=true;
            for(int e:rows){array<int,3> t{};int pn=-1,B=3*d;
                for(int f:rows){int x=f&e;B+=x==0?3:popcount(unsigned(x))==2?-1:0;int j=0;
                    for(int z=e;z;z&=z-1){int a=z&-z;if((1<<p)==a)pn=j;t[j++]+=(x==a)+4*(x==(e^a));}}
                auto it=bestG.find({d,t[0],t[1],t[2],pn});if(it==bestG.end()){good=false;break;}
                total+=20-it->second;W+=B;}
            if(good)out<<d<<' '<<ix<<' '<<p<<' '<<W<<' '<<total<<'\n';
        }
    }
}
