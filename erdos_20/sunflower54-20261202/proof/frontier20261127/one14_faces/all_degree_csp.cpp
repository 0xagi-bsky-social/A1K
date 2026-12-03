// Domain propagation on each physical triple's permitted degree colorings.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using U=unsigned;
int grade(array<int,4>D){sort(D.begin(),D.end());return ((D[0]-8)*7+D[1]-8)*49+(D[2]-8)*7+D[3]-8;}
int main(int argc,char**argv){
 if(argc!=22)return 2;array<int,15>ns{};for(int i=4;i<22;++i)++ns[stoi(argv[i])];
 array<int,15>caps{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};int gap=-12480;for(int d=8;d<=14;++d)gap+=ns[d]*caps[d];ifstream input(argv[1]),rows(argv[2]);ofstream output(argv[3]);
 map<int,set<array<int,3>>>domains;array<int,4>z;
 while(rows>>z[0]>>z[1]>>z[2]>>z[3]){
  for(int i=0;i<4;++i){array<int,3>v{};int j=0;for(int k=0;k<4;++k)if(k!=i)v[j++]=z[k]/32/100;sort(v.begin(),v.end());do{domains[z[i]/2].insert(v);}while(next_permutation(v.begin(),v.end()));}
 }
 string line;map<vector<int>,int>bank;long long leaves=0;
 while(getline(input,line)){
  istringstream f(line);int d,m;f>>d;if(d<8||d>14||!ns[d])continue;
  vector<array<int,3>> E;array<U,17>inc{};int n=0;bool ok=true;
  while(f>>m){if(bit_width(unsigned(m))>17){ok=false;break;}array<int,3>v;int a=0;for(U b=m;b;b&=b-1){int j=countr_zero(b);inc[j]|=1u<<E.size();v[a++]=j;n=max(n,j+1);}E.push_back(v);}
  if(!ok)continue;
  if(d<=9&&n>18-ns[8]-ns[9])continue;
  vector<int>B(d),u(d),C(d);int W=0;
  vector<vector<array<int,3>>> allowed(d);
  for(int j=0;j<d;++j){auto [a,b,c]=E[j];int v=popcount(inc[a])+popcount(inc[b])+popcount(inc[c]),pairs=popcount(inc[a]&inc[b])+popcount(inc[b]&inc[c])+popcount(inc[c]&inc[a]);
   C[j]=v-3;B[j]=6*d-3*v+2*pairs;u[j]=d-popcount(inc[a]|inc[b]|inc[c]);W+=B[j];
   auto it=domains.find((100*d+B[j])*16+u[j]);if(it==domains.end()){ok=false;break;}
   for(auto ar:it->second)if(C[j]<=2*d+ar[0]+ar[1]+ar[2]-54){
    if(d<=9&&min({ar[0],ar[1],ar[2]})<=9)continue;int small=0;bool any8=d==8,any10=d==10;
    for(int x:ar){small+=x<=9;any8|=x==8;any10|=x==10;}
    if(small>1||(any8&&any10))continue;allowed[j].push_back(ar);}
   if(allowed[j].empty()){ok=false;break;}
  }
  if(!ok||W<caps[d]-gap)continue;
  vector<int>gid(n);for(int a=0;a<n;++a){
   vector<pair<U,int>> parts;
   for(auto ar:E)if(find(ar.begin(),ar.end(),a)!=ar.end()){
    U v=0;for(int x:ar)if(x!=a)v|=1u<<x;int cnt=1;vector<pair<U,int>> nv;
    for(auto [s,e]:parts)if(s&v){cnt+=e;v|=s;}else nv.emplace_back(s,e);
    nv.emplace_back(v,cnt);parts=move(nv);
   }
   vector<int>sig;for(auto [s,e]:parts)sig.push_back(2*popcount(s)+(popcount(s)==e));sort(sig.begin(),sig.end());gid[a]=sig[0]+(sig.size()==2?32*sig[1]:0);
  }
  array<int,15>lim=ns;--lim[d];U initial=0;for(int x=8;x<=14;++x)if(lim[x])initial|=1u<<x;array<U,17>start{};fill(start.begin(),start.begin()+n,initial);
  auto search=[&](auto&&self,array<U,17>mask)->void{
   bool again=true;while(again){
    again=false;array<int,15>single{};for(int i=0;i<n;++i)if(has_single_bit(mask[i]))++single[countr_zero(mask[i])];
    U spent=0;for(int x=8;x<=14;++x){if(single[x]>lim[x])return;if(single[x]==lim[x])spent|=1u<<x;}
    for(int i=0;i<n;++i)if(!has_single_bit(mask[i])){U v=mask[i]&~spent;if(!v)return;again|=mask[i]!=v;mask[i]=v;}
    for(int j=0;j<d;++j){array<U,3> put{};auto [a,b,c]=E[j];for(auto [x,y,z]:allowed[j])
      if((mask[a]>>x&1)&&(mask[b]>>y&1)&&(mask[c]>>z&1)){put[0]|=1u<<x;put[1]|=1u<<y;put[2]|=1u<<z;}
     if(!put[0])return;for(int i=0;i<3;++i){int v=E[j][i];again|=put[i]!=mask[v];mask[v]=put[i];}
    }
   }
   int best=-1;for(int i=0;i<n;++i)if(popcount(mask[i])>1&&(best<0||popcount(mask[i])<popcount(mask[best])))best=i;
   if(best>=0){for(U v=mask[best];v;v&=v-1){auto next=mask;next[best]=v&-v;self(self,next);}return;}
   ++leaves;vector<int>key{d},gs;for(int j=0;j<d;++j){array<int,4>D{d,int(countr_zero(mask[E[j][0]])),int(countr_zero(mask[E[j][1]])),int(countr_zero(mask[E[j][2]]))};
    int f=*min_element(D.begin(),D.end())<=9;key.push_back((((100*d+B[j])*16+u[j])*2+f)*2401+grade(D));}
   sort(key.begin()+1,key.end());for(int i=0;i<n;++i){int x=countr_zero(mask[i]);if(d==x)continue;int id=(7*(min(d,x)-8)+max(d,x)-8)*512+gid[i];gs.push_back(d<x?id:-id);}
   sort(gs.begin(),gs.end());key.insert(key.end(),gs.begin(),gs.end());bank[key]=max(bank[key],W);
  };search(search,start);
 }
 for(auto &[q,w]:bank){output<<q[0]<<' '<<w;for(int i=1;i<(int)q.size();++i)output<<' '<<q[i];output<<'\n';}
 cout<<"CSP complete "<<leaves<<" projections "<<bank.size()<<'\n';
}
