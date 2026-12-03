#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=unsigned;using Word=uint64_t;
struct View {array<Word,8> graph{};array<int,8> role{};bool operator<(const View&b)const{return tie(graph,role)<tie(b.graph,b.role);}};
struct Atom {int from,a,b,role;};
struct Link {int d,n;vector<int>E;array<vector<Atom>,17> by;};
struct Row{array<int,3> point;vector<array<int,3>> opts;};
vector<Link> table;
int pack(int a,int b,int c,int w,int u,int t){return ((((a*32+b)*32+c)*90+w)*11+u)*2+t;}
void load(const char*file){ifstream input(file);if(!input)throw 1;string line;
 while(getline(input,line)){istringstream s(line);int d,j,w,n;s>>d>>j>>w>>n;if(d!=12&&d!=13)continue;
  Link L;L.d=d;L.n=n;vector<array<int,20>> data(d);
  for(auto&v:data){for(int&a:v)s>>a;L.E.push_back(v[0]);}
  for(int i=0;i<d;i++){int e=L.E[i],u=0;for(int y:L.E)u+=!(e&y);array<int,3> ord{};int k=0;for(U z=e;z;z&=z-1)ord[k++]=countr_zero(z);k=0;
   do{auto [p,a,b]=ord;int t=-1,need=(1<<a)|(1<<b);for(int y:L.E)t+=(need&y)==need;auto&r=data[i];L.by[p].push_back({i,a,b,pack(r[2+3*k],r[3+3*k],r[4+3*k],r[1],u,t)});k++;}while(next_permutation(ord.begin(),ord.end()));}
  table.push_back(move(L));
 }}
struct Case{
 int n,m;array<int,8>d{},active{};vector<Row> rows;array<vector<int>,8>ix;array<set<View>,8>banks;array<array<unordered_set<Word>,8>,8> projAvail;vector<int> seq;
 Case(const char*file){ifstream s(file);if(!s||!(s>>n>>m)||n>7||m>8)throw 2;for(int x=0;x<n;x++)s>>d[x];for(int x=0;x<n;x++)s>>active[x];
  for(int i=0;i<m;i++){Row v;int sz;for(int&x:v.point){s>>x;ix[x].push_back(i);}s>>sz;v.opts.resize(sz);for(auto&z:v.opts)for(int&a:z)s>>a;rows.push_back(v);}
  for(int x=0;x<n;x++)if(active[x])seq.push_back(x);stable_sort(seq.begin(),seq.end(),[&](int a,int b){return ix[a].size()>ix[b].size();});}
 void make(int x,const vector<int>&prior){auto occ=ix[x];vector<set<int>> accept;vector<array<int,2>> coords;
  for(int i:occ){int k=find(rows[i].point.begin(),rows[i].point.end(),x)-rows[i].point.begin();set<int> S;for(auto z:rows[i].opts)S.insert(z[k]);accept.push_back(S);array<int,2> o;int at=0;for(int k:rows[i].point)if(k!=x)o[at++]=k;coords.push_back(o);}
  for(const Link&L:table)if(L.d==d[x])for(int p=0;p<L.n;p++)if(L.by[p].size()==occ.size()*2){
   array<int,8>mp,rr{};mp.fill(-1);mp[x]=-2;U used=1u<<p;vector<vector<Atom>> choices;
   for(size_t k=0;k<occ.size();k++){choices.emplace_back();for(auto a:L.by[p])if(accept[k].count(a.role))choices.back().push_back(a);}
   auto place=[&](auto&&self,int k,U seen)->void{
    if(k!=(int)occ.size()){
     auto [y,z]=coords[k];for(auto a:choices[k]){if(seen>>a.from&1)continue;
      if((mp[y]>=0?mp[y]!=a.a:(used>>a.a&1))||(mp[z]>=0?mp[z]!=a.b:(used>>a.b&1)))continue;
      auto old=mp;U before=used;mp[y]=a.a;mp[z]=a.b;used|=(1u<<a.a)|(1u<<a.b);rr[occ[k]]=a.role;self(self,k+1,seen|(1u<<a.from));mp=old;used=before;
     }return;
    }
    array<int,17>bits{};vector<int>unfilled;for(int v=0;v<n;v++)if(mp[v]>=0)bits[mp[v]]=1<<v;else if(v!=x)unfilled.push_back(v);
    auto finish=[&](auto&&f,int k,U taken,int absent)->void{
     if(k!=(int)unfilled.size()){
      int v=unfilled[k];if(absent<17-L.n)f(f,k+1,taken,absent+1);
      for(U free=((1u<<L.n)-1)&~taken;free;free&=free-1){int q=countr_zero(free);bits[q]=1<<v;f(f,k+1,taken|(1u<<q),absent);bits[q]=0;}
      return;
     }
     array<int,14> tr{};int nr=0;
     for(int j=0;j<L.d;j++)if(!(seen>>j&1)){int v=1<<x;for(U a=L.E[j];a;a&=a-1)v|=bits[countr_zero(a)];tr[nr++]=v;}
     sort(tr.begin(),tr.begin()+nr);View w;w.role=rr;
     for(int y=0;y<n;y++)if(y!=x){Word g=0;for(int z=0;z<nr;z++)if(tr[z]>>y&1)g=g*128+tr[z];w.graph[y]=g;}
     for(int y:prior)if(!projAvail[y][x].count(w.graph[y]))return;banks[x].insert(w);
    };finish(finish,0,used,0);
   };place(place,0,0);
  }
  for(const auto&v:banks[x])for(int y=0;y<n;y++)if(y!=x)projAvail[x][y].insert(v.graph[y]);
 }
 bool run(){vector<int>prior;
  for(int x:seq){make(x,prior);cout<<x<<'='<<banks[x].size()<<' ';if(banks[x].empty()){cout<<"empty\n";return false;}prior.push_back(x);}
  size_t last=~size_t(0);while(true){size_t now=0;
   for(int x:seq){for(int y:seq)projAvail[x][y].clear();for(auto&v:banks[x])for(int y:seq)if(y!=x)projAvail[x][y].insert(v.graph[y]);}
   for(int i=0;i<m;i++){array<set<int>,3>roles;
    for(int k=0;k<3;k++){int x=rows[i].point[k];if(active[x])for(auto&v:banks[x])roles[k].insert(v.role[i]);}
    erase_if(rows[i].opts,[&](auto&a){for(int k=0;k<3;k++)if(active[rows[i].point[k]]&&!roles[k].count(a[k]))return true;return false;});
    if(rows[i].opts.empty()){cout<<"empty row\n";return false;}now+=rows[i].opts.size();
   }
   for(int x:seq){array<set<int>,8> need;for(int i:ix[x])for(auto r:rows[i].opts){int k=find(rows[i].point.begin(),rows[i].point.end(),x)-rows[i].point.begin();need[i].insert(r[k]);}
    erase_if(banks[x],[&](const View&v){for(int y:seq)if(y!=x&&!projAvail[y][x].count(v.graph[y]))return true;for(int i:ix[x])if(!need[i].count(v.role[i]))return true;return false;});
    if(banks[x].empty()){cout<<"empty core\n";return false;}now+=banks[x].size();
   }if(now==last)break;last=now;
  }
  vector<int>order=seq;stable_sort(order.begin(),order.end(),[&](int a,int b){return banks[a].size()<banks[b].size();});array<const View*,8>chosen{};long long leaves=0;
  auto dfs=[&](auto&&self,int pos)->bool{if(pos==(int)order.size())return true;int x=order[pos];
   for(auto&v:banks[x]){leaves++;bool ok=true;
    for(int y:order)if(chosen[y]&&chosen[y]->graph[x]!=v.graph[y])ok=false;if(!ok)continue;chosen[x]=&v;
    for(int i:ix[x]){bool hit=false;for(auto a:rows[i].opts){bool match=true;for(int k=0;k<3;k++){int u=rows[i].point[k];if(chosen[u]&&chosen[u]->role[i]!=a[k])match=false;}if(match){hit=true;break;}}if(!hit){ok=false;break;}}
    if(ok&&self(self,pos+1))return true;chosen[x]=nullptr;
   }return false;};bool result=dfs(dfs,0);cout<<"visits "<<leaves<<" terminal "<<result<<'\n';return result;
 }
};
int main(int argc,char**argv){if(argc<3)return 2;load(argv[1]);for(int i=2;i<argc;i++){cout<<argv[i]<<' ';Case c(argv[i]);c.run();}}
