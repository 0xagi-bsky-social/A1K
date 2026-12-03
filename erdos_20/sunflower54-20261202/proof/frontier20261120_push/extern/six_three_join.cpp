// Combine the two fully labeled hub projections with all seven traces avoiding both.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using V=vector<int>;using X=array<int,31>;
struct Cut{V j;int u;};
struct Table{vector<V> cols;set<V> states;};
int main(int argc,char**argv){
 if(argc!=2)return 2;
 ifstream f(argv[1]);int n,k,nc,nt;f>>n>>k>>nc>>nt;if(n!=31||k!=3||!f)return 2;
 X ts{},cap{};V H(k);for(int& t:ts)f>>t;for(int& h:H)f>>h;for(int& c:cap)f>>c;
 vector<Cut> cuts(nc);for(auto& C:cuts){int l;f>>l>>C.u;C.j.resize(l);for(auto& j:C.j)f>>j;}
 stable_sort(cuts.begin(),cuts.end(),[](auto&a,auto&b){return a.j.size()<b.j.size();});
 vector<Table> tables(nt);for(auto& T:tables){int a,b;f>>a>>b;T.cols.resize(a);
   for(auto& C:T.cols){int u;f>>u;C.resize(u);for(int& j:C)f>>j;}
   for(int j=0;j<b;j++){V s(a);for(int& z:s)f>>z;T.states.insert(s);}
 }
 if(!f)return 2;
 vector<pair<int,int>> opposite;vector<Cut> closed(n);
 for(int i=0;i<n;i++){
   auto& cut=closed[i];cut.u=13;for(int h:H)cut.u-=popcount(unsigned(h&ts[i]))>=2;
   for(int j=0;j<n;j++){if(popcount(unsigned(ts[j]&ts[i]))>=2)cut.j.push_back(j);
      if(i<j&&popcount(unsigned(ts[i]))==3&&popcount(unsigned(ts[j]))==3&&!(ts[i]&ts[j]))opposite.push_back({i,j});}
 }
 auto quick=[&](const X& x){
   for(int j=0;j<n;j++)if(x[j]>cap[j])return false;
   for(auto[i,j]:opposite)if(x[i]&&x[j])return false;
   for(int j=0;j<n;j++)if(x[j]&&popcount(unsigned(ts[j]))>=2){
      int s=0;for(int i:closed[j].j)s+=x[i];if(s>closed[j].u)return false;}
   for(auto& c:cuts){int s=0;for(int j:c.j)s+=x[j];if(s>c.u)return false;}
   return true;
 };
 vector<int> other;for(int j=0;j<n;j++)if(!(ts[j]&48))other.push_back(j);
 if(other.size()!=7)return 3;
 array<vector<X>,35> tail;X state{};
 auto populate=[&](auto&& self,int j,int s)->void{
   if(s>34)return;if(j==7){if(quick(state))tail[s].push_back(state);return;}
   int i=other[j];for(int a=0;a<=cap[i];a++){state[i]=a;self(self,j+1,s+a);}state[i]=0;};
 populate(populate,0,0);
 auto hub=[&](const Table&T,int p){vector<X> out;
   for(auto& r:T.states){X v{};for(int j=0;j<int(r.size());j++){if(T.cols[j].size()!=1||!(ts[T.cols[j][0]]&(1<<p)))exit(4);v[T.cols[j][0]]=r[j];}out.push_back(v);}return out;};
 auto a=hub(tables[nt-2],4),b=hub(tables[nt-1],5);
 long long pairs=0,combinations=0,cheap=0,success=0;X first{};
 for(const auto& x:a)for(const auto& y:b){
    bool ok=true;X u{};int sum=0;
    for(int j=0;j<n;j++){if((ts[j]&48)==48&&x[j]!=y[j]){ok=false;break;}
      u[j]=max(x[j],y[j]);sum+=u[j];}
    if(!ok||sum>34||!quick(u))continue;pairs++;
    for(const X& z:tail[34-sum]){
        combinations++;X row=u;for(int j:other)row[j]+=z[j];
        if(!quick(row))continue;cheap++;
        bool yes=true;
        for(int p=0;p<nt-2&&yes;p++){
            auto& T=tables[p];V v;for(auto &J:T.cols){int s=0;for(int j:J)s+=row[j];v.push_back(s);}
            yes=T.states.count(v);
        }
        if(yes){if(!success)first=row;success++;cout<<"survivor";for(int v:row)cout<<" "<<v;cout<<"\n";}
    }
 }
 cout<<"hubs "<<a.size()<<" "<<b.size()<<" compatible partials "<<pairs<<" joined tails "<<combinations
     <<" scalar survivors "<<cheap<<" full survivors "<<success<<"\n";
 if(success){cout<<"first";for(int x:first)cout<<" "<<x;cout<<"\n";}
}
