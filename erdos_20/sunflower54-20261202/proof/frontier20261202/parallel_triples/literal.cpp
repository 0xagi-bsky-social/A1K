// Enumerate complete exterior four-sets around two identical marked copies of a triple system.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
using Mask=unsigned;
bool delta(Mask a,Mask b,Mask c){return (a&b)==(a&c)&&(a&b)==(b&c);}
struct Item{Mask r;unsigned signature,occupied;};
int main(int argc,char**argv){
 assert(argc==6);ifstream input(argv[1]);int k=stoi(argv[2]),v=stoi(argv[3]),m=stoi(argv[4]);ofstream out(argv[5]);assert(input&&out);
 int minimum=m==14?9:m==15?8:6;Mask p=1u<<(v-2),q=1u<<(v-1),all=(q<<1)-1;
 int roots=0,failSupport=0,failGrade=0,failColor=0,retained=0;
 for(string l;getline(input,l);){
  istringstream stream(l);int d;Mask z,W=0;stream>>d;if(d!=k)continue;int id=roots++;
  vector<Mask>K,H;while(stream>>z){K.push_back(z);W|=z;}assert(int(K.size())==k);
  if(W>=p){++failSupport;out<<id<<" support\n";continue;}
  for(auto T:K){H.push_back(T|p);H.push_back(T|q);}
  array<int,18> degree{};for(auto r:H)for(Mask s=r;s;s&=s-1)degree[countr_zero(s)]++;
  bool invalid=false;for(int i=0;i<v;i++)if(degree[i]>m)invalid=true;
  if(invalid){++failGrade;out<<id<<" degree\n";continue;}
  vector<Mask> options;vector<vector<bool>> conflict;
  array<int,18> possible{},must{};int need=55-2*k;
  for(Mask r=15;r<=all;){Mask b=r&-r,h=r+b,next=h+(((h^r)/b)>>2);
   if(find(H.begin(),H.end(),r)==H.end()){
    bool ok=true;
    for(int i=0;i<int(H.size())&&ok;i++)for(int j=0;j<i;j++)if(delta(r,H[i],H[j])){ok=false;break;}
    for(Mask s=r;ok&&s;s&=s-1)if(degree[countr_zero(s)]==m)ok=false;
    if(ok){options.push_back(r);for(Mask s=r;s;s&=s-1)possible[countr_zero(s)]++;}
   }r=next;
  }
  if(int(options.size())<need)invalid=true;int u=0;
  for(int j=0;j<v;j++){u+=min(m,degree[j]+possible[j]);if(degree[j]+possible[j]<minimum)invalid=true;}
  if(u<220)invalid=true;
  if(invalid){++failGrade;out<<id<<" capacity "<<options.size()<<' '<<u<<'\n';continue;}
  // Build a partition into pairwise incompatible classes. Clashing pairs
  // always have a literal witness among the 2k fixed rows.
  vector<vector<Mask>>groups;
  auto color=[&](){
   groups.clear();for(auto t:options){bool placed=false;for(auto& G:groups){
     bool clash=true;for(auto r:G){bool bad=false;for(auto h:H)if(delta(r,t,h)){bad=true;break;}
      if(!bad){clash=false;break;}}
     if(clash){G.push_back(t);placed=true;break;}
    }if(!placed){groups.push_back({t});if(int(groups.size())>=need)return false;}}
   return true;};
  if(color()){++failColor;out<<id<<" color "<<groups.size()<<'\n';continue;}reverse(options.begin(),options.end());
  if(color()){++failColor;out<<id<<" reverse "<<groups.size()<<'\n';continue;}
  retained++;out<<id<<" retained "<<options.size()<<'\n';
 }
 cout<<"k "<<k<<" v "<<v<<" m "<<m<<" roots "<<roots<<" support "<<failSupport<<" degree "<<failGrade<<" coloring "<<failColor<<" retained "<<retained<<endl;
}
