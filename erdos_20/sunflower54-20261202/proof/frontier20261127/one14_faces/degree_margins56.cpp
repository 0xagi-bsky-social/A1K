// Enumerate actual singleton traces first, recovering pair-cell multiplicities in reverse from the degree margins.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
using namespace std;
int main(int argc,char**argv){
 if(argc!=2)return 2;ofstream out(argv[1]);map<array<int,4>,set<int>> all;
 for(int a=8;a<=14;++a)for(int b=a;b<=14;++b)for(int c=b;c<=14;++c)for(int d=c;d<=14;++d){
  array<int,4> D{a,b,c,d};
  for(int mask=0;mask<16;++mask){int tt=__builtin_popcount(mask);array<int,4> tri{};for(int i=0;i<4;++i)tri[i]=tt-((mask>>i)&1);
   for(int p01=0;p01<=3;++p01)for(int p02=0;p02<=3;++p02)for(int p03=0;p03<=3;++p03)
   for(int p12=0;p12<=3;++p12)for(int p13=0;p13<=3;++p13)for(int p23=0;p23<=3;++p23){
    int pt=p01+p02+p03+p12+p13+p23;
    int g=59-a-b-c-d+2*tt+pt;if(g<0||g>20)continue;
    array<int,4> p{p01+p02+p03,p01+p12+p13,p02+p12+p23,p03+p13+p23},u{};
    bool ok=true;for(int i=0;i<4;++i){u[i]=D[i]-1-tri[i]-p[i];if(u[i]<0||u[i]>10||(u[i]==10&&p[i]>6))ok=false;}
    if(!ok)continue;
    sort(u.begin(),u.end());if(u[2]>=9 || (u[3]==10&&u[2]>=8) || u[1]+u[2]+u[3]+2*g>61)continue;
    all[D].insert(g);
   }
  }
 }
 for(auto&[ds,gg]:all){for(int d:ds)out<<d<<' ';for(int g:gg)out<<g<<' ';out<<'\n';}
 for(int a=8;a<=14;++a)for(int b=a;b<=14;++b){int count=0;for(auto &[v,gg]:all){auto w=v;auto f=find(w.begin(),w.end(),a);if(f==w.end())continue;*f=0;if(find(w.begin(),w.end(),b)!=w.end())++count;}cout<<a<<' '<<b<<' '<<count<<'\n';}
}
