#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;namespace fs=std::filesystem;
using Triple=array<int,3>; using V=vector<int>; using Mask=unsigned;using Sig=array<int,9>;
struct Donor{int id,first,second,score,singles,t;};
using Choice=vector<Triple>;
uint64_t both(int d,int c,int a,int b){return (uint64_t(d*8+c)<<48)|(uint64_t(min(a,b))<<24)|max(a,b);}
struct Rules{
 map<pair<int,int>,vector<Donor>>pool;unordered_set<uint64_t>mates;map<Sig,Choice>cache;vector<array<int,4>>holes;
 Rules(const fs::path& dir,const fs::path& h){
  ifstream f(dir/"donors.txt");int d,id,c,a,b,w,u,t;while(f>>d>>id>>c>>a>>b>>w>>u>>t)pool[{d,c}].push_back({id,a,b,w,u,t});
  ifstream j(dir/"mates.txt");while(j>>d>>c>>a>>b)mates.insert(both(d,c,a,b));ifstream exc(h);string l;
  while(getline(exc,l)){istringstream f(l);array<int,4>e;for(int&v:e)f>>v;holes.push_back(e);}
  if(pool.empty()||mates.empty()||holes.empty())throw 1;
 }
 const Choice* options(const Sig&s){
  auto [where,fresh]=cache.try_emplace(s);if(!fresh)return &where->second;auto&out=where->second;
  int b0=s[0],u0=s[1],margin=s[8];const auto&A=pool[{s[5],s[2]}];const auto&B=pool[{s[6],s[3]}];const auto&C=pool[{s[7],s[4]}];
  for(auto a:A){if(a.t>margin)continue;for(auto b:B){if(a.first!=b.first||a.t!=b.t)continue;for(auto c:C){if(c.first!=a.second||c.second!=b.second||c.t!=a.t)continue;
   int tot=b0+a.score+b.score+c.score;if(tot%6)continue;int g=56-tot/6;
   if(g<0||g>20||a.singles+b.singles+c.singles+2*g!=60-margin+a.t)continue;
   array<int,4>v{u0,a.singles,b.singles,c.singles};sort(v.rbegin(),v.rend());if(v[1]>=8||(v[0]>=10&&v[1]>=7)||v[0]+v[1]+v[2]+2*g>(g==20?60:59))continue;
   bool legal=true;for(auto h:holes)if(g==h[3]&&v[0]>=h[0]&&v[1]>=h[1]&&v[2]>=h[2]){legal=false;break;}if(legal)out.push_back({a.id,b.id,c.id});
  }}}
  return &out;
 }
};
struct Link{
 int id,n;array<int,9>cost,B,U;array<Triple,9>colors,sites;array<Mask,9>edges;V fr,order;
 explicit Link(istringstream&f){f>>id;Mask all=0;for(int i=0;i<9;i++){f>>edges[i]>>cost[i]>>B[i]>>U[i];for(int&a:colors[i])f>>a;all|=edges[i];int z=0;for(Mask y=edges[i];y;y&=y-1)sites[i][z++]=countr_zero(y);}
 n=bit_width(all);fr.assign(n,0);for(auto s:sites)for(int a:s)fr[a]++;order.resize(n);iota(order.begin(),order.end(),0);sort(order.begin(),order.end(),[&](int a,int b){return fr[a]>fr[b];});}
};
struct Pass{
 uint64_t colored=0,rows=0,passes=0;array<int,15>freq;ofstream out;Rules&rules;
 Pass(const array<int,15>&s,fs::path dst,Rules&r):freq(s),out(dst),rules(r){}
 void run(const Link&L){if(L.n>18-freq[9])return;auto counts=freq;counts[9]--;array<int,18>grade{};
  array<array<pair<int,int>,9>,9> geometry; // Row positions at each common support vertex are recovered identically for both donor ends.
  auto verify=[&](){
   colored++;array<const Choice*,9>choices;array<int,9>order;
   for(int i=0;i<9;i++){
    auto [a,b,c]=L.sites[i];auto q=L.colors[i];int margin=18+grade[a]+grade[b]+grade[c]-53-L.cost[i];
    choices[i]=rules.options({L.B[i],L.U[i],q[0],q[1],q[2],grade[a],grade[b],grade[c],margin});if(choices[i]->empty())return;order[i]=i;
   } rows++;sort(order.begin(),order.end(),[&](int a,int b){return choices[a]->size()<choices[b]->size();});
   vector<V> hist(L.n);auto assign=[&](auto&&self,int k)->bool{if(k==9)return true;int i=order[k];
    for(auto c:*choices[i]){bool ok=true;for(int z=0;z<3&&ok;z++){int v=L.sites[i][z];for(int prev:hist[v])if(!rules.mates.contains(both(grade[v],L.fr[v],c[z],prev))){ok=false;break;}}if(!ok)continue;
     for(int z=0;z<3;z++)hist[L.sites[i][z]].push_back(c[z]);if(self(self,k+1))return true;
     for(int z=0;z<3;z++)hist[L.sites[i][z]].pop_back();
    }return false;
   };if(!assign(assign,0))return;passes++;out<<L.id;for(int i=0;i<L.n;i++)out<<' '<<grade[i];out<<" |";for(auto p:choices)out<<' '<<p->size();out<<'\n';
  };
  auto lab=[&](auto&&self,int k)->void{if(k==L.n){verify();return;}int v=L.order[k];for(int g=10;g<=14;g++)if(counts[g]){if(g+9<array<int,7>{0,19,19,20,20,21,22}.at(L.fr[v]))continue;
    grade[v]=g;bool ok=true;for(int i=0;i<9&&ok;i++)if(L.edges[i]>>v&1){int w=0;for(int x:L.sites[i])w+=grade[x]?grade[x]:14;if(w<35+L.cost[i])ok=false;}
    if(ok){counts[g]--;self(self,k+1);counts[g]++;}grade[v]=0;
  }};lab(lab,0);
 }
};
int main(int ac,char**av){if(ac<4)return 2;fs::path dir=av[1];Rules R(dir,av[2]);ifstream in(dir/"anchors.txt");vector<Link>links;string l;while(getline(in,l)){istringstream f(l);links.emplace_back(f);}
 if(links.empty())throw 4;for(int i=3;i<ac;i++){string tag=av[i];fs::path dst=dir/(tag+".raw");if(fs::exists(dst))continue;
 string s=tag;replace(s.begin(),s.end(),'-',' ');istringstream f(s);array<int,15>d{};int q;while(f>>q)d.at(q)++;d[14]=10;
 {Pass P(d,dst.string()+".part",R);for(auto&L:links)P.run(L);cout<<tag<<" eligible "<<P.colored<<" local "<<P.rows<<" simultaneous "<<P.passes<<'\n'<<flush;}fs::rename(dst.string()+".part",dst);}
}
