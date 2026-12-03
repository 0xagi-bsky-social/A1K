// Recover an admissible row directly by choosing all ten trace-cell multiplicities.
#include <algorithm>
#include <array>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
using namespace std;
int main(int argc,char**argv){
 if(argc!=21)return 2;ifstream in(argv[1]);ofstream out(argv[2]);array<int,15>ns{};for(int i=3;i<21;++i)++ns[stoi(argv[i])];
 set<int> tags;int z;in>>z>>z;while(in>>z)tags.insert(z);set<array<int,4>>rows;
 for(int a=8;a<=14;++a)for(int b=a;b<=14;++b)for(int c=b;c<=14;++c)for(int d=c;d<=14;++d){
  array<int,4>D{a,b,c,d};int small=(a<=9)+(b<=9)+(c<=9)+(d<=9);if(small>1)continue;auto counts=ns;bool ok=true;for(int x:D)if(--counts[x]<0)ok=false;if(!ok)continue;
  for(int t=0;t<16;++t){int total=__builtin_popcount(t);array<int,4>T{};for(int i=0;i<4;++i)T[i]=total-((t>>i)&1);
   for(int q=0;q<4096;++q){int ix=0,pt=0,v=q;array<int,4>P{};
    bool good=true;for(int i=0;i<4;++i)for(int j=i+1;j<4;++j){int p=v%4;v/=4;pt+=p;P[i]+=p;P[j]+=p;if(1+p+total-((t>>i)&1)-((t>>j)&1)>6)good=false;}
    if(!good)continue;int g=59-a-b-c-d+pt+2*total;if(g<0||g>20)continue;
    array<int,4>u{},tag{};for(int i=0;i<4;++i){
     u[i]=D[i]-1-T[i]-P[i];if(u[i]<0||u[i]>10||(u[i]==10&&P[i]>6)){good=false;break;}
     int B=3*(D[i]+u[i])-T[i];tag[i]=((D[i]*100+B)*16+u[i])*2+small;if(!tags.count(tag[i])){good=false;break;}
    }
    if(!good)continue;sort(u.begin(),u.end());if(u[2]>=9||(u[3]==10&&u[2]>=8)||u[3]+u[2]+u[1]+2*g>61)continue;
    sort(tag.begin(),tag.end());rows.insert(tag);
   }
  }
 }
 for(auto r:rows)out<<r[0]<<' '<<r[1]<<' '<<r[2]<<' '<<r[3]<<'\n';
}
