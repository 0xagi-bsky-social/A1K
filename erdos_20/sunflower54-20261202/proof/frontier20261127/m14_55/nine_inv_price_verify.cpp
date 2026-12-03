// Direct integer evaluation of a low/nonlow incidence price on the raw physical systems.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <string>
#include <vector>
using namespace std;namespace fs=std::filesystem;
using M=uint32_t;using Num=int64_t;using V=vector<int>;using L=vector<Num>;using Row=array<Num,4>;
const array<int,15>caps{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};
Num token(int d,int b,int u,bool low,int grade){return (Num(2*((100*d+b)*16+u)+low)<<16)|grade;}
int word(array<int,4> ds){sort(ds.begin(),ds.end());return ds[0]+16*ds[1]+256*ds[2]+4096*ds[3];}
struct Star{int d,w;L t,g;auto operator<=>(const Star&)const=default;};
struct Raw{
 V e,b,u,c,graph,slots;int w=0,n;
 Raw(V r):e(move(r)){M all=0;for(M m:e)all|=m;n=bit_width(all);slots.assign(n,0);
  for(int i=0;i<e.size();i++){M y=e[i];int repeated=0,dis=0;for(M z:e){int shared=popcount(z&y);dis+=shared==0;repeated+=shared==2;}
   u.push_back(dis);c.push_back(e.size()-1-dis+repeated);b.push_back(3*(e.size()+dis)-repeated);w+=b.back();for(M z=y;z;z&=z-1)slots[countr_zero(z)]|=1<<i;}
  for(int s=0;s<n;s++){
   vector<set<int>>a(n);for(M m:e)if(m>>s&1){M q=m^(1u<<s);int u=countr_zero(q),v=bit_width(q)-1;a[u].insert(v);a[v].insert(u);}
   set<int>live;for(int i=0;i<n;i++)if(a[i].size())live.insert(i);V parts;
   while(!live.empty()){V frontier{*live.begin()};live.erase(frontier[0]);bool cyc=true;for(size_t k=0;k<frontier.size();k++){int z=frontier[k];cyc&=a[z].size()==2;for(int y:a[z])if(live.erase(y))frontier.push_back(y);}parts.push_back(2*frontier.size()+cyc);}
   sort(parts.begin(),parts.end());if(parts.empty()||parts.size()>2)throw 1;graph.push_back(parts[0]+(parts.size()==2?32*parts[1]:0));
  }
 }
};
struct Run{
 array<int,15> freq{};set<Star>stars;set<Row>rows;map<Num,Num>p,q;int scale,slack=-11952;Num target;
 Run(const string&tag,const fs::path&dir){string inventory=tag;replace(inventory.begin(),inventory.end(),'-',' ');istringstream in(inventory);int dg;while(in>>dg)freq.at(dg)++;freq[14]=10;
  for(int d=9;d<=14;d++)slack+=caps[d]*freq[d];ifstream pi(dir/(tag+".price"));if(!(pi>>scale>>target))throw 3;char kind;Num a,v;while(pi>>kind>>a>>v)(kind=='p'?p:q)[a]=v;
  ifstream fr(dir/"all_rows.txt");array<int,4>d,b,u;while(fr>>d[0]>>b[0]>>u[0]){for(int i=1;i<4;i++)fr>>d[i]>>b[i]>>u[i];array<int,15>ct{};for(int k:d)ct[k]++;bool ok=true;
   for(int k=0;k<15;k++)if(ct[k]>freq[k])ok=false;if(!ok)continue;bool low=ct[9]>0;int w=word(d);Row r;for(int i=0;i<4;i++)r[i]=token(d[i],b[i],u[i],low,d[i]==9?w:0);
   sort(r.begin(),r.end());rows.insert(r);}
 }
 void low(const vector<Raw>&bank,const fs::path&src){ifstream f(src);if(!f)throw 4;string s;while(getline(f,s)){istringstream in(s);int j;in>>j;const auto&r=bank.at(j);if(caps[9]-r.w>slack)continue;V g(r.n);for(int&d:g)in>>d;char sep;in>>sep;if(sep!='|')throw 5;
  Star a{9,r.w,{},{}};for(int i=0;i<9;i++){array<int,4>ds{9,0,0,0};int k=1;for(M z=r.e[i];z;z&=z-1)ds[k++]=g[countr_zero(z)];a.t.push_back(token(9,r.b[i],r.u[i],true,word(ds)));}
  for(int i=0;i<r.n;i++)a.g.push_back(4096*g[i]+r.graph[i]);sort(a.g.begin(),a.g.end());sort(a.t.begin(),a.t.end());stars.insert(move(a));
 }}
 void ordinary(int d,const Raw&r){if(caps[d]-r.w>slack||!freq[d]||r.n>17)return;int count=freq[9],heavy=10-(d==14),spare=17-r.n;
  auto marks=[&](auto&&self,int j,int left,M low,M occupied)->void{
   if(left<=spare){
    vector<pair<M,int>> needs;bool possible=true;for(int i=0;i<d;i++){
     int need=14+r.c[i]-2*d+4*popcount(M(r.e[i])&low);M choices=r.e[i]&~low;if(need>popcount(choices)){possible=false;break;}if(need>0)needs.push_back({choices,need});}
    auto f=[&](auto&&recur,M chosen)->bool{
     if(popcount(chosen)>heavy)return false;M pick=0;int gap=0;for(auto [m,n]:needs){int delta=n-popcount(m&chosen);if(delta>gap){gap=delta;pick=m&~chosen;}}
     if(!gap)return true;if(popcount(chosen)+gap>heavy)return false;for(M z=pick;z;z&=z-1)if(recur(recur,chosen|(z&-z)))return true;return false;
    };
    if(possible&&f(f,0)){Star a{d,r.w,{},{}};for(int i=0;i<d;i++)a.t.push_back(token(d,r.b[i],r.u[i],occupied>>i&1,0));
     for(M z=low;z;z&=z-1)a.g.push_back(4096*d+r.graph[countr_zero(z)]);sort(a.t.begin(),a.t.end());sort(a.g.begin(),a.g.end());stars.insert(move(a));}
   }if(!left)return;for(int a=j;a<r.n;a++)if(!(r.slots[a]&occupied))self(self,a+1,left-1,low|(1u<<a),occupied|r.slots[a]);};marks(marks,0,count,0,0);
 }
 void check(const string&tag){
  size_t before=stars.size(),br=rows.size();while(true){set<Num>rt,st,l,h;
   for(auto&r:rows)rt.insert(r.begin(),r.end());for(auto&s:stars)(s.d==9?l:h).insert(s.g.begin(),s.g.end());
   size_t n=stars.size()+rows.size();erase_if(stars,[&](const Star&s){return any_of(s.t.begin(),s.t.end(),[&](auto t){return !rt.contains(t);})||any_of(s.g.begin(),s.g.end(),[&](auto x){return !l.contains(x)||!h.contains(x);});});
   for(auto&s:stars)st.insert(s.t.begin(),s.t.end());erase_if(rows,[&](const Row&r){return any_of(r.begin(),r.end(),[&](auto t){return !st.contains(t);});});if(n==stars.size()+rows.size())break;
  }
  array<Num,15>u;u.fill(numeric_limits<Num>::min());for(auto&s:stars){Num v=Num(scale)*s.w;for(Num t:s.t)v+=p.at(t);for(Num x:s.g)v+=(s.d==9?1:-1)*q.at(x);u[s.d]=max(u[s.d],v);}
  Num floor=numeric_limits<Num>::max();for(auto&r:rows){Num v=0;for(Num t:r)v+=p.at(t);floor=min(v,floor);}Num upper=-55*floor;for(int d=9;d<=14;d++)if(freq[d]){if(u[d]==numeric_limits<Num>::min())throw 6;upper+=freq[d]*u[d];}
  cout<<tag<<" raw "<<before<<' '<<br<<" reduced "<<stars.size()<<' '<<rows.size()<<" integer "<<upper<<" scale "<<scale<<" agrees "<<(target==upper)<<'\n'<<flush;if(target!=upper||upper>=11952*Num(scale))throw 7;
 }
};
int main(int ac,char**av){if(ac<4)return 2;ifstream in(av[1]);array<vector<Raw>,15>catalogue;string line;while(getline(in,line)){istringstream f(line);int d;f>>d;if(d<9||d>14)continue;V v;int t;while(f>>t)v.push_back(t);catalogue[d].emplace_back(v);}
 fs::path dir=av[2];for(int i=3;i<ac;i++){string tag=av[i];if(!fs::exists(dir/(tag+".price"))||!fs::exists(dir/(tag+".raw")))continue;Run r(tag,dir);r.low(catalogue[9],dir/(tag+".raw"));for(int d=10;d<=14;d++)for(auto&z:catalogue[d])r.ordinary(d,z);r.check(tag);}
}
