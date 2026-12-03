#define main archived_single_profile_main
#include "hub15_outside.cpp"
#undef main
#include <set>
struct NeedUnion{int demand;array<int,16> counts;};
struct Stats{
 vector<array<int,16>> cap;vector<int> close,dis;
 vector<array<array<int,16>,16>> available;
 array<int,16> size{},knownTrace{};vector<NeedUnion> unions;bool dead=false;
};
Stats survey(int n,int h,U K,const vector<U>&core,const vector<U>&added){
 const U q=1u<<10,hub=1u<<h;vector<U> f=core;f.insert(f.end(),added.begin(),added.end());Stats st;
 for(U y:added)++st.knownTrace[cls(K,y)];
 for(U a:core)for(U b:added)if((a&hub)==0&&(b&q))throw 4;
 vector<pair<U,U>> tests;
 for(unsigned i=0;i<f.size();++i)for(unsigned j=0;j<i;j++)if(!(f[i]&f[j]&(q|hub)))tests.push_back({f[i]|f[j],f[i]&f[j]});
 vector<int> subset(1u<<n);set<U> marked;
 for(U x:f)for(U t=x;t;t=(t-1)&x){++subset[t];if(popcount(t)<=3)marked.insert(t);}
 st.available.resize(f.size());st.cap.resize(f.size());st.close.assign(f.size(),14);st.dis.assign(f.size(),13);
 for(unsigned i=0;i<f.size();i++){
  for(int j=0;j<16;j++)st.cap[i][j]=array<int,5>{20,8,3,1,1}[popcount((U)j)];
  for(U y:f){int t=cls(f[i],y);st.cap[i][t]--;if(!t)--st.dis[i];if(popcount((U)t)>=2)--st.close[i];}
  if(st.close[i]<0||*min_element(st.cap[i].begin(),st.cap[i].end())<0){st.dead=true;return st;}
 }
 vector<pair<U,int>>checks;
 for(U t:marked){int k=popcount(t);int lower=array<int,4>{0,6,18,29}[k];for(U x:f)lower-=bool(x&t);
  if(lower>0){checks.push_back({t,lower});st.unions.push_back({lower,{}});}}
 vector<U>pool;vector<int>group;
 for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int l=b+1;l<n;l++)for(int d=l+1;d<n;d++){
  U y=(1u<<a)|(1u<<b)|(1u<<l)|(1u<<d);if(y&(q|hub))continue;bool ok=true;
  for(U t=(y-1)&y;t;t=(t-1)&y)if(subset[t]>=array<int,4>{0,16,6,2}[popcount(t)]){ok=false;break;}if(!ok)continue;
  for(auto [M,T]:tests)if((y&M)==T){ok=false;break;}if(!ok)continue;int near=1;
  vector<int> bin;for(unsigned i=0;i<f.size();i++){int t=cls(f[i],y);bin.push_back(t);
   if(!st.cap[i][t]||(popcount((U)t)>=2&&(!st.close[i]||++near>14))){ok=false;break;}}
  if(!ok)continue;int g=cls(K,y);++st.size[g];pool.push_back(y);group.push_back(g);
  for(unsigned i=0;i<f.size();i++)++st.available[i][g][bin[i]];
  for(unsigned i=0;i<checks.size();i++)if(checks[i].first&y)++st.unions[i].counts[g];
 }
 return st;
}
bool permits(const Stats&st,const vector<int>&v,int need){
 if(st.dead)return false;vector<int>active;int tot=0;
 for(int g=0;g<16;g++){int count=v[g]-st.knownTrace[g];if(count<0||count>st.size[g])return false;if(count)active.push_back(g);tot+=count;}
 if(tot!=need||active.size()>8)throw 6;
 for(const auto&u:st.unions){
  int can=0;for(int g:active)can+=min(v[g]-st.knownTrace[g],u.counts[g]);
  if(can<u.demand)return false;
 }
 for(unsigned i=0;i<st.cap.size();i++){Flow flow;
  for(unsigned k=0;k<active.size();k++){
   int g=active[k];flow.m[0][k+1]=v[g]-st.knownTrace[g];
   for(int t=0;t<16;t++)flow.m[1+k][9+t]=st.available[i][g][t];}
  for(int t=0;t<16;t++)flow.m[9+t][t==0?29:(popcount((U)t)==1?27:26)]=st.cap[i][t];
  flow.m[26][27]=st.close[i];flow.m[27][29]=need-max(0,st.dis[i]);
  if(flow.m[27][29]<0||flow.maxflow(need)<need)return false;
 }
 return true;
}
int main(){int c,n,h,k,d,ng,ns;U K;while(cin>>c>>n>>h>>K>>k>>d>>ng>>ns){
 vector<U>core(k);for(U&r:core)cin>>r;vector<int>ids(ng);vector<vector<int>>vs(ng,vector<int>(16));for(int g=0;g<ng;g++){cin>>ids[g];for(int&v:vs[g])cin>>v;}
 vector<vector<int>>yes(ng);
 for(int s=0;s<ns;s++){vector<U>extra(d);for(U&r:extra)cin>>r;auto st=survey(n,h,K,core,extra);
  for(int j=0;j<ng;j++)if(permits(st,vs[j],57-k-d))yes[j].push_back(s);}
 for(int j=0;j<ng;j++){cout<<c<<" "<<ids[j]<<" "<<ns<<" "<<yes[j].size();for(int it:yes[j])cout<<" "<<it;cout<<std::endl;}
}}
