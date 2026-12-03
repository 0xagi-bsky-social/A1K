// Independent physical-board replay. Conditions on every pair are computed from
// site incidence columns. Color cells and branch order use standard bitsets.
#include <algorithm>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <vector>
using namespace std;
constexpr int LIM=1300;using BS=bitset<LIM>;using V=vector<int>;
struct Checker{
 int n=0,required=0;long long nodes=0,budget=0;bool capped=false;
 V rows,fixed;vector<BS> sites,pairBlocks,original;
 vector<BS> groups;V cap;
 void inventory(int v,int m,bool outside){
  auto add=[&](auto fee,int maximum){
   for(int f:fixed)maximum-=fee(f);BS mask;for(int i=0;i<n;i++)if(fee(rows[i]))mask[i]=1;
   if(int(mask.count())>maximum){groups.push_back(mask);cap.push_back(maximum);}
  };
  for(int j=0;j<v;j++){int one=1<<j;add([&](int x){return bool(x&one);},17);}
  for(int j=0;j<v;j++)for(int k=0;k<j;k++){int pair=(1<<j)|(1<<k);add([&](int x){return (x&pair)==pair;},6);}
  for(int f:fixed){add([&](int x){return !bool(x&f);},20);for(int t=f;t;t&=t-1){int q=t&-t;add([&](int x){return (x&f)==q;},10);}}
  if(!outside){
   int u=3<<m;int remaining=32;for(int q:fixed)remaining-=popcount(unsigned(q&u));BS mask;for(int i=0;i<n;i++)mask[i]=bool(rows[i]&u);
   groups.push_back(mask);cap.push_back(remaining);
  }
 }vector<vector<BS>> at;
 static bool flower(int a,int b,int c){return !((a&b&~c)|(a&c&~b)|(b&c&~a));}
 bool check(BS pool,int k,int d){
  if(!k)return true;if(++nodes>budget){capped=true;return false;}if(int(pool.count())<k)return false;
  vector<BS> palette;
  for(BS rest=pool;rest.any();){
   BS cell,avail=rest;while(avail.any()){int j=avail._Find_first();cell[j]=1;avail[j]=0;avail&=~at[d][j];}
   palette.push_back(cell);rest&=~cell;
  }
  if(int(palette.size())<k)return false;
  for(size_t j=0;j<groups.size();j++)if(cap[j]<k){
   int free=0;for(auto &classMask:palette){free+=(classMask&~groups[j]).any();if(free+cap[j]>=k)break;}
   if(free+cap[j]<k)return false;
  }
  for(int color=int(palette.size())-1;color>=k-1;color--){
   for(BS cand=palette[color];cand.any();){
    int i=cand._Find_first();cand[i]=0;pool[i]=0;BS live=pool&at[d][i];
    if(int(live.count())<k-1)continue;
    bool ok=true;V changed;for(int t=0;t<int(groups.size());t++)if(groups[t][i]){
      if(cap[t]==0){ok=false;break;}changed.push_back(t);if(!--cap[t])live&=~groups[t];}
    if(!ok){for(int t:changed)cap[t]++;continue;}
    for(size_t j=live._Find_first();j<LIM;j=live._Find_next(j))at[d+1][j]=at[d][j]&~pairBlocks[i*n+j];
    bool yes=check(live,k-1,d+1);for(int t:changed)cap[t]++;if(yes)return true;if(capped)return false;
   }
  }
  return false;
 }
 void run(const string& line,int a,int b,int v,bool outside,int wanted,long long limit,int id){
  V raw;int z;istringstream input(line);while(input>>z)raw.push_back(z);
  int m=bit_width(unsigned(*max_element(raw.begin(),raw.end()))),R=15<<m;
  fixed={R};for(int j=0;j<a;j++)fixed.push_back(raw[j]|(1<<m));for(int j=a+1;j<int(raw.size());j++)fixed.push_back(raw[j]|(2<<m));
  for(int i0=0;i0<v;i0++)for(int i1=i0+1;i1<v;i1++)for(int i2=i1+1;i2<v;i2++)for(int i3=i2+1;i3<v;i3++){
   int x=(1<<i0)|(1<<i1)|(1<<i2)|(1<<i3);int q=x&R;
   if(outside){if(q&(3<<m))continue;}
   else if(q==(1<<m)||q==(2<<m)||find(fixed.begin(),fixed.end(),x)!=fixed.end())continue;
   bool ok=true;for(int j=1;ok&&j<int(fixed.size());j++)for(int i=0;i<j;i++)if(flower(x,fixed[i],fixed[j])){ok=false;break;}if(ok)rows.push_back(x);
  }
  n=rows.size();required=outside?wanted:wanted-fixed.size();budget=limit;
  if(n>LIM){cout<<id<<" pool "<<n<<" result oversized"<<endl;return;}
  BS all;for(int i=0;i<n;i++)all[i]=1;
  V degree(n);for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(none_of(fixed.begin(),fixed.end(),[&](int f){return flower(f,rows[i],rows[j]);})){++degree[i];++degree[j];}
  V order(n),old=rows;iota(order.begin(),order.end(),0);stable_sort(order.begin(),order.end(),[&](int x,int y){return degree[x]>degree[y];});for(int i=0;i<n;i++)rows[i]=old[order[i]];
  inventory(v,m,outside);
  original.resize(n);sites.resize(v);pairBlocks.resize(n*n);
  for(int i=0;i<n;i++)for(int j=0;j<v;j++)if(rows[i]>>j&1)sites[j][i]=1;
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   int x=rows[i],y=rows[j];if(any_of(fixed.begin(),fixed.end(),[&](int f){return flower(f,x,y);}))continue;
   original[i][j]=original[j][i]=1;BS f=all;
   for(int k=0;k<v;k++){int parity=((x>>k)&1)+((y>>k)&1);if(parity==1)f&=~sites[k];if(parity==2)f&=sites[k];}
   pairBlocks[i*n+j]=pairBlocks[j*n+i]=f;
  }
  at.resize(required+1,vector<BS>(n));at[0]=original;
  bool found=check(all,required,0);
  cout<<id<<" board "<<v<<" pool "<<n<<" required "<<required<<" nodes "<<nodes<<" result "<<(capped?"budget":found?"witness":"closed")<<endl;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;int a=stoi(argv[1]),b=stoi(argv[2]);string ln;vector<string> all;
 ifstream in("pair_portfolio_"+to_string(a)+"_"+to_string(b)+".txt");while(getline(in,ln))all.push_back(ln);
 int i,v,out,wanted;long long limit;while(cin>>i>>v>>out>>wanted>>limit){Checker c;c.run(all.at(i),a,b,v,out,wanted,limit,i);}return 0;
}
