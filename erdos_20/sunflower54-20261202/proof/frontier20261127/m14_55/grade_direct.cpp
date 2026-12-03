// Independent integer check over independently colored literal triple systems.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;using mask=uint32_t;using key=uint64_t;using num=int64_t;
const array<int,15> cap{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};
const array<int,7> joint{0,19,19,20,20,21,22};
using path=vector<int>;
struct component{bool circle;vector<path>walks;};using picture=vector<component>;
picture pairgraph(const vector<mask>&E,int j){
 array<vector<int>,17>A;for(mask m:E)if(m>>j&1){int a=-1,b=-1;for(int t=0;t<17;t++)if(t!=j&&(m>>t&1)){if(a<0)a=t;else b=t;}A[a].push_back(b);A[b].push_back(a);}
 set<int> todo;for(int i=0;i<17;i++)if(!A[i].empty())todo.insert(i);picture out;
 while(!todo.empty()){int start=*todo.begin();set<int> vertices{start};path front{start};for(int x=0;x<front.size();x++)for(int t:A[front[x]])if(vertices.insert(t).second)front.push_back(t);
  for(int t:vertices)todo.erase(t);bool closed=all_of(front.begin(),front.end(),[&](int i){return A[i].size()==2;});
  component c{closed,{}};
  for(int a:vertices)if(closed||A[a].size()==1)for(int b:A[a]){path v{a,b};int cur=b,prev=a;while(v.size()<vertices.size()){int n=-1;for(int z:A[cur])if(z!=prev)n=z;if(n<0)throw 4;prev=cur;cur=n;v.push_back(n);}c.walks.push_back(v);}
  out.push_back(c);
 }return out;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream physical(argv[1]),rows(argv[2]),price(argv[3]);if(!physical||!rows||!price)return 3;
 int board,scale;num goal;price>>board>>goal>>scale;array<int,15>m{};for(int i=0;i<board;i++){int d;price>>d;m[d]++;}
 unordered_map<key,num>pc,pp;int tag;key x;num y;while(price>>tag>>x>>y)(tag?pp:pc)[x]=y;
 unordered_set<key>rowset;num rowfloor=numeric_limits<num>::max();string line;long long rowcount=0;
 while(getline(rows,line)){istringstream s(line);num v=0;key t;int k=0;while(s>>t){v+=pc.at(t);rowset.insert(t);k++;}if(k!=4)throw 5;rowcount++;rowfloor=min(rowfloor,v);}
 array<num,15>maxima;maxima.fill(numeric_limits<num>::min());array<long long,15>count{};int slack=-11952;for(int d=9;d<=14;d++)slack+=m[d]*cap[d];
 while(getline(physical,line)){istringstream f(line);int d;f>>d;if(d<9||d>14||!m[d])continue;vector<mask>E;mask w,vertices=0;while(f>>w){E.push_back(w);vertices|=w;}int n=bit_width(vertices);if(n>=board)continue;
  vector<int>B(d),U(d),C(d),jointness(n);int W=0;for(int i=0;i<d;i++){int rep=0;for(mask q:E){rep+=popcount(q&E[i])==2;U[i]+=(q&E[i])==0;}
   B[i]=3*(d+U[i])-rep;C[i]=d-1-U[i]+rep;W+=B[i];}if(cap[d]-W>slack)continue;
  vector<picture>G;for(int t=0;t<n;t++){for(mask e:E)jointness[t]+=e>>t&1;G.push_back(pairgraph(E,t));}
  vector<int>g(n);array<int,15>rem=m;rem[d]--;vector<int>classes;for(int z=9;z<=14;z++)if(rem[z])classes.push_back(z);
  // Assign the most numerous grade implicitly. Other grades can use a subset of the actual positions and occupy the spare sites.
  sort(classes.begin(),classes.end(),[&](int a,int b){return rem[a]<rem[b]||(rem[a]==rem[b]&&a<b);});
  auto calculate=[&](){num val=scale*(num)W;for(int i=0;i<d;i++){array<int,4>a{d,0,0,0};int j=1,sm=0;for(mask z=E[i];z;z&=z-1){int t=countr_zero(z);a[j++]=g[t];sm+=g[t];}
    if(2*d+sm<53+C[i])return;sort(a.begin(),a.end());key sig=((((key)a[3]*16+a[2])*16+a[1])*16+a[0])|((key)((d*100+B[i])*16+U[i])<<16);
    if(!rowset.count(sig))return;val+=pc.at(sig);}
   for(int j=0;j<n;j++)if(g[j]!=d){vector<key> comp;
    for(const auto&c:G[j]){key best=~key(0);for(const auto&walk:c.walks){key v=0;for(int t:walk)v=v*8+g[t]-8;best=min(v,best);}comp.push_back(best*16+2*c.walks[0].size()+c.circle);}
    sort(comp.begin(),comp.end());if(comp.empty()||comp.size()>2)throw 6;key tok=key(min(d,g[j])*16+max(d,g[j]))*(key(1)<<46)+comp[0]*(key(1)<<23)+(comp.size()==2?comp[1]:0);auto it=pp.find(tok);if(it==pp.end())throw 7;val+=(d<g[j]?1:-1)*it->second;}
   count[d]++;maxima[d]=max(maxima[d],val);};
  auto pick=[&](auto&& self,int ci,int start,int left,int spare)->void{
   int kind=classes[ci];if(ci+1==classes.size()){if(n-count_if(g.begin(),g.end(),[](int z){return z!=0;})>left)return;vector<int> last;
    for(int j=0;j<n;j++)if(!g[j]){if(d+kind<joint.at(jointness[j]))return;last.push_back(j);}
    for(int j:last)g[j]=kind;calculate();for(int j:last)g[j]=0;return;}
   if(left<=spare)self(self,ci+1,0,rem[classes[ci+1]],spare-left);
   if(!left)return;for(int j=start;j<n;j++)if(!g[j]&&d+kind>=joint.at(jointness[j])){g[j]=kind;self(self,ci,j+1,left-1,spare);g[j]=0;}
  };pick(pick,0,0,rem[classes[0]],board-1-n);
 }
 num upper=-55*rowfloor-11952*(num)scale;for(int d=9;d<=14;d++)if(m[d]){if(!count[d])throw 8;upper+=m[d]*maxima[d];cout<<"degree "<<d<<" occurrences "<<count[d]<<" exact "<<maxima[d]<<'\n';}
 cout<<"rows "<<rowcount<<" minimum "<<rowfloor<<" scale "<<scale<<" numerator "<<upper<<" requested "<<goal<<'\n';return upper==goal?0:9;
}
