// Exact per-row transport from the four-hub histogram into residual fibre capacities.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;using U=unsigned;
int cls(U bits,U x){int a=0,k=0;for(;bits;bits&=bits-1,k++)if(x&(bits&-bits))a|=1<<k;return a;}
bool sf(U a,U b,U c){return (a&b)==(a&c)&&(a&b)==(b&c);}
struct Flow{
 int m[30][30]{},head[30]{},dist[30]{};int size=30;
 bool build(){fill(dist,dist+size,-1);dist[0]=0;queue<int>q;q.push(0);while(!q.empty()){int a=q.front();q.pop();for(int b=0;b<size;b++)if(m[a][b]&&dist[b]<0){dist[b]=dist[a]+1;q.push(b);}}return dist[size-1]>=0;}
 int dfs(int a,int flow){if(a==size-1)return flow;for(int&b=head[a];b<size;b++)if(dist[b]==dist[a]+1&&m[a][b]){int send=dfs(b,min(flow,m[a][b]));if(send){m[a][b]-=send;m[b][a]+=send;return send;}}return 0;}
 int maxflow(int target){int value=0;while(value<target&&build()){fill(head,head+size,0);while(value<target){int send=dfs(0,target-value);if(!send)break;value+=send;}}return value;}
};
int main(){int c,id,n,h,Hcount,Qcount,slots;U K;while(cin>>c>>id>>n>>h>>K>>Hcount>>Qcount>>slots){
 vector<U> star(Hcount);for(U&r:star)cin>>r;vector<int>v(16);for(int&x:v)cin>>x;vector<int>survive;U q=1u<<10,hub=1u<<h;
 for(int j=0;j<slots;j++){vector<U>f=star;for(int i=0;i<Qcount;i++){U x;cin>>x;f.push_back(x);}
  int need=57-f.size();vector<int>remaining=v;for(int i=Hcount;i<(int)f.size();i++)--remaining[cls(K,f[i])];
  if(*min_element(remaining.begin(),remaining.end())<0)continue;
  vector<array<int,16>>cap(f.size());vector<int>nb(f.size(),14),minimum(f.size(),13);
  vector<U> pairU,pairI;for(unsigned i=0;i<f.size();i++)for(unsigned l=0;l<i;l++)if(!((f[i]&f[l])&(q|hub))){pairU.push_back(f[i]|f[l]);pairI.push_back(f[i]&f[l]);}
  vector<int> d1(n);vector<array<int,18>>d2(n);int d3[18][18][18]{};
  for(U x:f){vector<int>p;for(int a=0;a<n;a++)if(x>>a&1)p.push_back(a);for(int a:p){++d1[a];for(int b:p)if(a<b){++d2[a][b];for(int l:p)if(b<l)++d3[a][b][l];}}}
  bool dead=false;
  for(unsigned i=0;i<f.size();i++){for(int t=0;t<16;t++)cap[i][t]=array<int,5>{20,8,3,1,1}[popcount((U)t)];
   for(U z:f){int b=cls(f[i],z);--cap[i][b];if(!b)--minimum[i];if(popcount((U)b)>=2)--nb[i];}
   if(*min_element(cap[i].begin(),cap[i].end())<0||nb[i]<0)dead=true;}
  if(dead)continue;
  vector<U> pool;vector<int>classes;array<int,16>counts{};
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int l=b+1;l<n;l++)for(int d=l+1;d<n;d++){U y=(1u<<a)|(1u<<b)|(1u<<l)|(1u<<d);if(y&(q|hub))continue;
   int t=cls(K,y);if(!remaining[t])continue;bool ok=true;array<int,4>p={a,b,l,d};
   for(int x:p){if(d1[x]>=16)ok=false;for(int z:p)if(x<z){if(d2[x][z]>=6)ok=false;for(int g:p)if(z<g&&d3[x][z][g]>=2)ok=false;}}
   if(!ok)continue;
   for(unsigned i=0;i<pairU.size();i++)if((y&pairU[i])==pairI[i]){ok=false;break;}if(!ok)continue;
   int near=1;for(unsigned i=0;i<f.size();i++){int g=cls(f[i],y);if(!cap[i][g]){ok=false;break;}if(popcount((U)g)>=2){if(!nb[i]){ok=false;break;}++near;}}
   if(ok&&near<=14){pool.push_back(y);classes.push_back(t);++counts[t];}
  }
  for(int t=0;t<16;t++)if(counts[t]<remaining[t])dead=true;if(dead)continue;
  vector<int> active;for(int t=0;t<16;t++)if(remaining[t])active.push_back(t);if(active.size()>8)throw 3;
  for(unsigned i=0;i<f.size();i++){Flow flow;int far=26,occupied=27,out=29;
   // vertices 1..8 are hub traces, 9..24 exact fibres, 26 collects close rows.
   for(unsigned k=0;k<active.size();k++){int t=active[k];flow.m[0][k+1]=remaining[t];}
   for(unsigned k=0;k<pool.size();k++){int a=find(active.begin(),active.end(),classes[k])-active.begin();++flow.m[1+a][9+cls(f[i],pool[k])];}
   for(int z=0;z<16;z++)flow.m[9+z][z==0?out:(popcount((U)z)==1?occupied:far)]=cap[i][z];
   flow.m[far][occupied]=nb[i];flow.m[occupied][out]=need-max(0,minimum[i]);
   if(flow.m[occupied][out]<0||flow.maxflow(need)<need){dead=true;break;}
  }
  if(!dead)survive.push_back(j);
 }
 cout<<c<<" "<<id<<" "<<slots<<" "<<survive.size();for(int s:survive)cout<<" "<<s;cout<<endl;
}}
