// Color the globally independent sites of degree at most nine in each complete point-link.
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
using namespace std;using V=vector<int>;using T=array<int,3>;using H=array<int,10>;
struct Link{int d,span,w;V k,rows,inc,mult;};int neg=-100000000;
int main(int argc,char**argv){assert(argc==7);ifstream links(argv[1]),domain(argv[2]);assert(links&&domain);map<V,int> marked;int d,m;while(domain>>d>>m){V k(d);for(int& t:k)domain>>t;marked[k]=m;}
vector<Link> all,peaks;for(string l;getline(links,l);){istringstream f(l);Link t{};f>>t.d;t.k.resize(t.d);for(auto& r:t.k)f>>r;if(t.d<7||t.d>16)continue;int U=0;for(int r:t.k)U|=r;t.span=bit_width(unsigned(U));if(t.span>17)continue;t.mult.assign(t.span,0);t.inc.assign(t.span,0);t.rows.assign(t.span,0);for(int i=0;i<t.d;i++){int r=t.k[i],w=3*t.d;for(auto s:t.k){int c=popcount(unsigned(s&r));w+=3*(c==0)-(c==2);}t.w+=w;for(int z=r;z;z&=z-1){int j=countr_zero(unsigned(z));t.mult[j]++;t.inc[j]+=w;t.rows[j]|=1<<i;}}
if(t.d==16)peaks.push_back(move(t));else{V k=t.k;sort(k.begin(),k.end());if(marked.at(k))all.push_back(move(t));}}
for(int arg=3;arg<6;arg++){string file=argv[arg];int root=stoi(file.substr(file.rfind('_')+1));ifstream cases(file);assert(cases);int ncase=0;map<H,array<set<T>,10>> cache;
for(string l;getline(cases,l);){istringstream f(l);H h{};for(int& j:h)f>>j;string sep;f>>sep;assert(sep=="|");int v,seven=0;while(f>>v)seven|=1<<v;int nL=h[0]+h[1]+h[2],Tlow=7*h[0]+8*h[1]+9*h[2];if(Tlow>55){cout<<root<<' '<<ncase++<<" excluded degree sum"<<endl;continue;}
array<set<T>,10> P;bool stored=cache.count(h);if(stored)P=cache.at(h);
auto add=[&](const Link& t,bool central){int d=t.d;auto& dest=P[d-7];if(d<=9){if(t.span>18-nL)return;V req;for(int c:t.mult)req.push_back(max(19-d,16+c-d));sort(req.rbegin(),req.rend());V avail;for(int j=9;j>=3;j--)for(int z=0;z<h[j];z++)avail.push_back(j+7);bool ok=true;for(int i=0;i<t.span;i++)if(req[i]>avail[i])ok=false;if(ok)dest.insert({t.w,d,t.w});return;}
// Marks represent distinct low sites. Their incident-row masks must be disjoint.
auto walk=[&](auto&& self,int a,int seats,int mask,int selected,int inc)->void{if(a==t.span){if(seats+17-t.span<nL)return;int sevenIn=central?seven:0;if(central&&(selected&sevenIn)!=sevenIn)return;V capacities;for(int j=2;j>=0;j--)for(int z=0;z<h[j];z++)capacities.push_back(j+7);
V demands;for(int bits=selected;bits;bits&=bits-1){int i=countr_zero(unsigned(bits));int need=max(19-d,16+t.mult[i]-d);if(central&&(sevenIn>>i&1)){if(need>7)return;auto it=find(capacities.begin(),capacities.end(),7);assert(it!=capacities.end());capacities.erase(it);}else demands.push_back(need);}sort(demands.rbegin(),demands.rend());for(int i=0;i<int(demands.size());i++)if(demands[i]>capacities[i])return;
int k=popcount(unsigned(mask));if(central&&Tlow-k>39)return;dest.insert({t.w,k,inc});return;}
if(!central||!(seven>>a&1))self(self,a+1,seats,mask,selected,inc);if(seats<nL&&!(mask&t.rows[a])&&d+9>=max(19,16+t.mult[a]))self(self,a+1,seats+1,mask|t.rows[a],selected|(1<<a),inc+t.inc[a]);};walk(walk,0,0,0,0,0);};
if(!stored){for(auto& t:all)if(h[t.d-7])add(t,false);cache[h]=P;}add(peaks.at(root),true);
bool ok=true;int best=10000000,exitMode=-1;int sizes=0;for(int j=0;j<10;j++){sizes+=P[j].size();if(h[j]&&P[j].empty())ok=false;}
// Local complete-link weights, low-row charges and their complements are priced in integer units.
int mode=0;for(auto [A,B]:vector<pair<int,int>>{{1,0},{0,1},{1,-1},{1,1},{1,2},{1,4},{1,8},{2,-1},{4,-1},{4,1},{3,-2},{8,-1},{3,2}}){if(!ok)break;int required=B>=0?A*12228+B*222*Tlow:(A+B)*12228-B*222*(55-Tlow);assert(A+B>=0);int target=4*Tlow;V dp(target+1,neg),nxt(target+1);dp[0]=0;
for(int j=0;j<10;j++)if(h[j]){array<int,17> best{};best.fill(neg);for(auto [w,k,b]:P[j])best[k]=max(best[k],A*w+B*b);for(int c=0;c<h[j];c++){fill(nxt.begin(),nxt.end(),neg);for(int i=0;i<=target;i++)if(dp[i]>neg)for(int k=0;k<=16&&k+i<=target;k++)if(best[k]>neg)nxt[i+k]=max(nxt[i+k],dp[i]+best[k]);dp.swap(nxt);}}
if(dp[target]<required){ok=false;exitMode=mode;}if(mode==0)best=dp[target];mode++;}
cout<<root<<' '<<ncase++<<' '<<(ok?"open":"excluded")<<" weight "<<best<<" mode "<<exitMode<<" records "<<sizes<<endl;}
}
}
