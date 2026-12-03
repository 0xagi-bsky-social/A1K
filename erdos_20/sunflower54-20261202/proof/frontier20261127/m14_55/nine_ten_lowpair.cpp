// Match two complete nine-stars at their ten common fourteen-sites and common twelve-site.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;using M=unsigned;using W=uint64_t;using V=vector<int>;using Edges=vector<pair<int,int>>;
struct Graph{array<int,18> deg{};array<M,18>adj{};int shape=0;M live=0;Edges edges;
 Graph()=default;
 Graph(const vector<M>&E,int s){for(M r:E)if((r>>s)&1){M m=r^(1u<<s);int a=countr_zero(m),b=bit_width(m)-1;edges.emplace_back(a,b);deg[a]++;deg[b]++;adj[a]|=1u<<b;adj[b]|=1u<<a;live|=m;}
 V parts;for(M todo=live;todo;){M c=todo&-todo,last=0;while(last!=c){last=c;for(M m=last;m;m&=m-1)c|=adj[countr_zero(m)];}bool circle=true;for(M z=c;z;z&=z-1)circle&=deg[countr_zero(z)]==2;parts.push_back(2*popcount(c)+circle);todo&=~c;}
 sort(parts.begin(),parts.end());if(parts.size()>2)throw 9;for(int a:parts)shape=32*shape+a;}
};
using Hist=array<int8_t,9>;
struct Pair{vector<Hist> profiles;unordered_set<W> wl;};
W mix(W s,W t){return (s^t)*1099511628211ull;}
W wl(const Graph&A,const Graph&B,const array<int,18>&m){array<vector<pair<int,int>>,18>adj;M live=0;
 for(auto [a,b]:A.edges){adj[a].emplace_back(b,1);adj[b].emplace_back(a,1);live|=1u<<a|1u<<b;}
 for(auto [a,b]:B.edges){int x=m[a],y=m[b];adj[x].emplace_back(y,2);adj[y].emplace_back(x,2);live|=1u<<x|1u<<y;}
 array<W,18>v{},next{};for(M z=live;z;z&=z-1)v[countr_zero(z)]=1;
 for(int i=0;i<3;i++){for(M z=live;z;z&=z-1){int a=countr_zero(z);array<W,4>keys;int n=0;for(auto [b,c]:adj[a])keys.at(n++)=mix(v[b],c);sort(keys.begin(),keys.begin()+n);W h=mix(1234567891,v[a]);for(int k=0;k<n;k++)h=mix(h,keys[k]);next[a]=h;}v=next;}
 vector<W> sorted;for(M z=live;z;z&=z-1)sorted.push_back(v[countr_zero(z)]);sort(sorted.begin(),sorted.end());W h=1;for(W z:sorted)h=mix(h,z);return h;
}
struct Bank{
 map<array<int,3>,Pair> tables;
 Bank(const char*file){ifstream f(file);string l;array<int,18>identity;iota(identity.begin(),identity.end(),0);
 while(getline(f,l)){istringstream in(l);int d;in>>d;if(d!=12&&d!=14)continue;vector<M>E;M e,span=0;while(in>>e){E.push_back(e);span|=e;}int n=bit_width(span);if(n>17)continue;vector<Graph>at;for(int i=0;i<n;i++)at.emplace_back(E,i);
 for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b&&!(at[a].live>>b&1)){auto&pool=tables[{d,at[a].shape,at[b].shape}];Hist h{};for(int v=0;v<n;v++){int k=3*at[a].deg[v]+at[b].deg[v];if(k)h[k]++;}
 if(find(pool.profiles.begin(),pool.profiles.end(),h)==pool.profiles.end())pool.profiles.push_back(h);pool.wl.insert(wl(at[a],at[b],identity));}}}
};
struct Model{int index,j,n;vector<M> rows;array<Graph,11>graph;bool light;
 Model(istringstream&f){f>>index>>j>>n;V img(n);int high=0,lightcount=0;for(int i=0;i<n;i++){int g;f>>g;if(g==14)img[i]=high++;else if(g==12)img[i]=10;else if(g==10){lightcount++;img[i]=11;}else throw 3;}if(high!=10||lightcount>1)throw 3;light=lightcount;
 for(int i=0;i<9;i++){M e,y=0;f>>e;for(;e;e&=e-1)y|=1u<<img[countr_zero(e)];rows.push_back(y);}for(int i=0;i<11;i++)graph[i]=Graph(rows,i);}
};
struct Case{const Model&a;const Model&b;Bank&B;array<int,18>mp;array<array<const Pair*,11>,11>pairs{};V order;
 unsigned long long nodes=0,final=0,sur=0;ostream&out;
 Case(const Model&A,const Model&C,Bank&bank,ostream&f):a(A),b(C),B(bank),out(f){mp.fill(-1);for(int i=10;i<18;i++)mp[i]=i;
 for(int iz=0;iz<11;iz++)for(int jz=0;jz<11;jz++)if((iz==10)==(jz==10)){int d=iz==10?12:14;auto it=B.tables.find({d,a.graph[iz].shape,b.graph[jz].shape});if(it!=B.tables.end())pairs[jz][iz]=&it->second;}
 for(int i=0;i<10;i++)order.push_back(i);sort(order.begin(),order.end(),[&](int x,int y){
  auto score=[&](int t){int cnt=0;for(int i=0;i<10;i++)cnt+=(pairs[t][i]!=nullptr);return 100*cnt-4*b.graph[t].edges.size()-int(b.graph[10].live>>t&1);};return score(x)<score(y);});}
 bool ok(){for(int q=0;q<11;q++)if(mp[q]>=0){int y=mp[q];auto*T=pairs[q][y];if(!T)return false;Hist h{};for(int t=0;t<16;t++)if(mp[t]>=0){int k=3*a.graph[y].deg[mp[t]]+b.graph[q].deg[t];if(k)h[k]++;}
  bool good=false;for(auto&g:T->profiles){bool yes=true;for(int k=1;k<9;k++)if(h[k]>g[k]){yes=false;break;}if(yes){good=true;break;}}if(!good)return false;}return true;}
 void dfs(int depth,M used){nodes++;if(!ok())return;if(depth==10){final++;
  for(int t=0;t<11;t++){int x=mp[t];if(!pairs[t][x]->wl.contains(wl(a.graph[x],b.graph[t],mp)))return;}sur++;out<<a.index<<' '<<b.index;for(int t=0;t<16;t++)out<<' '<<mp[t];out<<'\n';return;}
  int q=order[depth];for(M raw=1023u&~used;raw;raw&=raw-1){int x=countr_zero(raw);if(!pairs[q][x])continue;mp[q]=x;dfs(depth+1,used|(1u<<x));mp[q]=-1;}}
 void run(){dfs(0,0);if(a.light&&b.light){swap(mp[11],mp[12]);dfs(0,0);}}
};
int main(int argc,char**argv){if(argc!=4)return 2;Bank B(argv[1]);ifstream f(argv[2]);ofstream out(argv[3]);string l;vector<Model>M;while(getline(f,l)){istringstream g(l);M.emplace_back(g);}int n=0;for(int i=0;i<M.size();i++)for(int j=i;j<M.size();j++){Case C(M[i],M[j],B,out);C.run();cout<<i<<' '<<j<<" nodes "<<C.nodes<<" count-compatible "<<C.final<<" labelled compatible "<<C.sur<<'\n'<<flush;n++;}cout<<"pairs "<<n<<'\n';}
