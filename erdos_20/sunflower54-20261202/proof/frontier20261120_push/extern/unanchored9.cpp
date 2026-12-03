// Candidate nineteen-row intersecting families on nine sites, marked by an available
// singleton outsider trace. The marked point is site eight. We reconstruct its
// entire link from the intersecting rank-three catalogue, then select the
// other rows in increasing order. Domain of possible outside traces is exact.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using M=unsigned;
using Bits=__uint128_t;
using Rows=vector<M>;
bool sf(M a,M b,M c){return (a&b)==(a&c)&&(a&c)==(b&c);}
int first(Bits x){auto low=uint64_t(x);return low?__builtin_ctzll(low):64+__builtin_ctzll(uint64_t(x>>64));}
int pop(Bits x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
int required=84, shortmin=0, shortmax=2, doublemin=0;
struct Run{
 Rows fixed,pool; M mark=256;
 array<int,512> deg{};
 array<array<Bits,70>,70> forbidden{};
 array<array<Bits,70>,70> trace_bad{};
 array<Bits,70> compatible{},trace_base{};
 Rows traces;
 uint64_t nodes=0,ends=0,live=0,scuts=0;
 int maxcap=-1;
 int capacity(Bits ts,bool full,bool improved,int =3){
  struct Col{M t;int n,w;};vector<Col> cs;
  using Hist=array<int,4>;
  auto price=[](const Hist& a,int cap){int ans=0;for(int w=3;w;--w){int z=min(cap,a[w]);ans+=w*z;cap-=z;}return ans;};
  int total=0;
  for(int l=0;l<int(traces.size());++l){
   M t=traces[l];int k=popcount(t);if(l<127&&!(ts&(Bits(1)<<l)))continue;
   if(l>=127){bool ok=true;for(auto a:fixed)for(auto b:fixed)if(a!=b&&sf(a,b,t))ok=false;if(!ok)continue;}
   int hits=0;for(auto a:fixed)hits+=bool(a&t);
   if(full&&k==3&&hits==19)continue;
   int c=min((k==1?16:k==2?6:2)-deg[t],20-hits);
   if(deg[t])c=min(c,k==1?8:k==2?3:1);
   if(c>0){cs.push_back({t,c,4-k});total+=(4-k)*c;}
  }
  if(!improved||total<required)return total;
  for(M h:fixed){
   array<int,512> room{};array<Hist,512> hist{};
   for(M a=h;;a=(a-1)&h){int k=popcount(a);room[a]=(k==4?0:k==3?1:k==2?3:k==1?8:20);if(!a)break;}
   for(M v:fixed)if(v!=h)--room[v&h];for(auto col:cs)hist[col.t&h][col.w]+=col.n;
   int bound=0;for(M a=h;;a=(a-1)&h){bound+=price(hist[a],room[a]);if(!a)break;}if(bound<required)return bound;
  }
  while(total>=required){int gain=0;M key=0,sr=0;
   for(M a=1;a<512;++a)if(popcount(a)<=2){Hist h{};int cost=0;for(auto col:cs)if((col.t&a)==a){h[col.w]+=col.n;cost+=col.n*col.w;}
    int diff=cost-price(h,(popcount(a)==1?16:6)-deg[a]);if(diff>gain){key=a;sr=0;gain=diff;}}
   for(M h:fixed){array<int,512> room{},ws{};array<Hist,512> f{};
    for(M s=h;;s=(s-1)&h){int k=popcount(s);room[s]=(k==4?0:k==3?1:k==2?3:k==1?8:20);if(!s)break;}
    for(M q:fixed)if(q!=h)--room[q&h];for(auto col:cs){f[h&col.t][col.w]+=col.n;ws[h&col.t]+=col.n*col.w;}
    for(M s=h;;s=(s-1)&h){int diff=ws[s]-price(f[s],room[s]);if(diff>gain){gain=diff;key=s;sr=h;}if(!s)break;}}
   if(!gain)break;total-=gain;
   erase_if(cs,[&](Col c){return sr?(c.t&sr)==key:(c.t&key)==key;});
  }
  return total;
 }
 void push(M f,int step){for(M g=f;g;g=(g-1)&f)deg[g]+=step;}
 void visit(Bits avail,Bits legal,array<Bits,70> adj,int need){
  ++nodes;
  if(!need){++ends; if(deg[256]==0)return;
    int cap=capacity(legal,true,true);maxcap=max(maxcap,cap);if(cap>=required&&(!shortmin||capacity(legal,true,true,shortmax)>=shortmin)){++live;std::cerr<<"survives";for(auto a:fixed)std::cerr<<" "<<a;std::cerr<<std::endl;}return;
  }
  if(pop(avail)<need)return;
  if(pop(legal)<=20 && (capacity(legal,false,false)<required||(shortmin&&capacity(legal,false,false,shortmax)<shortmin))){++scuts;return;}
  // Upper-bound a clique by greedy independent color classes.
  array<int,70> order{},color{};int m=0,c=0;
  for(Bits uncolored=avail;uncolored;){
    ++c;Bits cur=uncolored;
    while(cur){int i=first(cur);Bits b=Bits(1)<<i;
      cur&=~b;uncolored&=~b;cur&=~adj[i];order[m]=i;color[m++]=c;
    }
  }
  for(int j=m-1;j>=0&&color[j]>=need;--j){
    int i=order[j];Bits bit=Bits(1)<<i;avail&=~bit;M f=pool[i];if(deg[f])continue;
    bool valid=true;for(M s=f;s;s=(s-1)&f)if(deg[s]>=(popcount(s)==1?16:popcount(s)==2?6:2)){valid=false;break;}
    if(!valid)continue;
    Bits next=avail&adj[i],nl=legal&~trace_base[i];auto na=adj;
    // selected variable pair indices are reconstructed via the fixed rows
    for(auto h:fixed)if(!(h&256)){
       auto a=lower_bound(pool.begin(),pool.end(),h); int k=a-pool.begin();
       nl&=~trace_bad[i][k];
    }
    for(Bits o=next;o;o&=o-1){int k=first(o);na[k]&=~forbidden[i][k];}
    fixed.push_back(f);push(f,1);visit(next,nl,na,need-1);push(f,-1);fixed.pop_back();
  }
 }
 void go(const Rows& seed){
  fixed=seed;for(auto x:fixed)push(x,1);
  for(M x=1;x<256;x++)if(popcount(x)==4){
    bool ok=true;for(auto a:fixed){if(!(x&a)||sf(mark,x,a))ok=false;for(auto b:fixed)if(a!=b&&sf(x,a,b))ok=false;}
    if(ok)pool.push_back(x);
  }
  for(M t=1;t<512;t++)if(popcount(t)<=3&&(mark==256||popcount(t)>=2)){
    bool ok=true;for(auto a:fixed)for(auto b:fixed)if(a!=b&&sf(t,a,b))ok=false;
    if(ok)traces.push_back(t);
  }
  // Up to 129 total traces. The singleton mark forbids its own supersets
  // only in special cases. Entries after 127 are checked directly.
  
  int n=pool.size();
  for(int i=0;i<n;i++){M x=pool[i];
    for(int l=0;l<min(127,int(traces.size()));l++)for(auto h:fixed)if(sf(traces[l],h,x))trace_base[i]|=Bits(1)<<l;
    for(int k=0;k<n;k++)if(k!=i){M y=pool[k];bool ok=bool(x&y)&&!sf(mark,x,y);
       for(auto a:fixed)if(sf(a,x,y))ok=false;
       if(ok)compatible[i]|=Bits(1)<<k;
       for(int l=0;l<n;l++)if(l!=i&&l!=k&&sf(x,y,pool[l]))forbidden[i][k]|=Bits(1)<<l;
       for(int l=0;l<min(127,int(traces.size()));l++)if(sf(x,y,traces[l]))trace_bad[i][k]|=Bits(1)<<l;
    }
  }
  visit((Bits(1)<<n)-1,(Bits(1)<<min(127,int(traces.size())))-1,compatible,19-int(seed.size()));
 }
};
int main(int argc,char**argv){
 if(auto x=getenv("SHORE_NONEMPTY"))required=stoi(x);
 if(auto x=getenv("SHORE_SHORTMAX"))shortmax=stoi(x);
 if(auto x=getenv("SHORE_SHORT"))shortmin=stoi(x);
 if(auto x=getenv("SHORE_PAIRS"))doublemin=stoi(x);
 int n,id=-1;
 if(argc==4){
  while(cin>>n){++id;Rows f(n);for(M& x:f)cin>>x;
     if(id<stoi(argv[1])||id>stoi(argv[2]))continue;
     Run job;job.mark=384;job.go(f);
     cout<<id<<" "<<n<<" "<<job.nodes<<" "<<job.ends<<" "<<job.scuts<<" "<<job.live<<" "<<job.maxcap<<endl;
  }
  return 0;
 }

 while(cin>>n){id++;Rows f(n);for(auto& x:f)cin>>x;
    if(n>8||*max_element(f.begin(),f.end())>=256||id<stoi(argv[1])||id>stoi(argv[2]))continue;
    for(M& x:f)x|=256;
    Run job;job.go(f);cout<<id<<" "<<n<<" "<<job.nodes<<" "<<job.ends<<" "<<job.scuts<<" "<<job.live<<" "<<job.maxcap<<endl;
 }
}
