// Ten-site extension test. Every bit position in compatible[] denotes a
// four-set away from the marked point. At most C(9,4)=126 positions occur.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <bitset>
#include <iostream>
#include <vector>
using namespace std;
using M=unsigned;using Bits=__uint128_t;using Trace=bitset<385>;using Rows=vector<M>;
int first(Bits x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
int countbits(Bits x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
bool flower(M a,M b,M c){return (a&b)==(a&c)&&(a&c)==(b&c);}
int cap(M s){constexpr int caps[]={0,16,6,2,1};return caps[popcount(s)];}
struct Search{
 M mark=512,fiber=0,marked_row=0;int end=73;
 Rows H,rows,T;array<int,1024>d{};
 array<array<Bits,126>,126> kill{};
 array<array<Trace,126>,126> deny{};
 array<Bits,126> adj{};
 array<Trace,126> old{};
 struct Swap {M a,b;array<int,126> image;};vector<Swap> swaps;
 vector<int> taken;
 long long nodes=0,leaves=0,remain=0,colors=0,prices=0;int highest=0;
 void update(M x,int a){for(M u=x;u;u=(u-1)&x)d[u]+=a;}
 int bound(const Trace& live,bool full,bool deep_empty){
    int end=deep_empty?21:70;
    struct Column {M a;int count,weight;};vector<Column> cols;
    int total=0,doubles=0;
    for(int i=live._Find_first();i<int(T.size());i=live._Find_next(i)){
       M t=T[i];int k=popcount(t),u=cap(t)-d[t];if(k==4||(deep_empty&&k==3))continue;if(deep_empty)u=min(u,9);int w=deep_empty?1:4-k;
       int meeting=0;for(M h:H)meeting+=bool(h&t);
       u=min(u,20-meeting);
       if(d[t])u=min(u,k==1?8:k==2?3:1);
       if(u>0){cols.push_back({t,u,w});total+=u*w;if(k==2)doubles+=u;}
    }
    if(mark!=512&&doubles<(deep_empty?21:32))return 0;
    if(total<end)return total;
    auto limit=[](const array<int,4>& hist,int capacity){
      int upper=0;for(int w=3;w>0;w--){int chosen=min(capacity,hist[w]);capacity-=chosen;upper+=chosen*w;}return upper;
    };
    for(M h:H){
       int used[16]{},ss[16]{},i=0;
       array<array<int,4>,16> avail{};
       for(M v=h;;v=(v-1)&h){ss[i++]=v;if(!v)break;}
       for(M other:H)if(other!=h){int j=0;while(ss[j]!=(h&other))++j;++used[j];}
       for(auto col:cols){int j=0;while(ss[j]!=(h&col.a))++j;avail[j][col.weight]+=col.count;}
       int value=0;for(int j=1;j<16;j++){int k=popcount(unsigned(ss[j]));value+=limit(avail[j],(k==0?(deep_empty?9:20):k==1?8:k==2?3:1)-used[j]);}
       if(value<end)return value;
    }
    if(!full)return total;
    while(total>=end){
      int best=0;M key=0,root=0;
      for(M g=1;g<1024;g++)if(popcount(g)<=2){
        array<int,4> hist{};int covered=0;
        for(auto c:cols)if((c.a&g)==g){hist[c.weight]+=c.count;covered+=c.count*c.weight;}
        int gain=covered-limit(hist,deep_empty?min(9,cap(g)-d[g]):cap(g)-d[g]);
        if(gain>best){best=gain;key=g;root=0;}
      }
      for(M h:H){
        array<int,1024> used{},covered{};array<array<int,4>,1024> hist{};
        for(M a:H)if(a!=h)++used[a&h];
        for(auto c:cols){hist[h&c.a][c.weight]+=c.count;covered[h&c.a]+=c.count*c.weight;}
        for(M t=h;;t=(t-1)&h){int k=popcount(t);if(k<4){
          int gain=covered[t]-limit(hist[t],(k==0?(deep_empty?9:20):k==1?8:k==2?3:1)-used[t]);
          if(gain>best){best=gain;root=h;key=t;}
        }if(!t)break;}
      }
      if(!best)break;total-=best;
      erase_if(cols,[&](auto c){return root?(c.a&root)==key:(c.a&key)==key;});
    }
    return total;
 }
 int absolute(const Trace& live,bool deep){
   // Every outsider is nonempty when !deep. Otherwise reserve at least
   // eleven empty rows, at most fifteen, and omit at most two red outsiders.
   int required=deep?21:38,total=0;
   vector<pair<M,int>> cols;
   for(int i=live._Find_first();i<int(T.size());i=live._Find_next(i)){
      M t=T[i];int k=popcount(t);
      if(deep&&k>=3)continue;
      int n=20;for(M h:H)if(h&t)--n;
      n=min(n,cap(t)-d[t]);
      if(d[t])n=min(n,k==1?8:k==2?3:1);
      if(deep)n=min(n,9);
      if(n>0){cols.emplace_back(t,n);total+=n;}
   }
   if(total<required)return total;
   using Table=array<int,16>;
   vector<array<int,16>> sub(H.size()),res(H.size());
   for(int j=0;j<int(H.size());j++){
      M h=H[j];int k=0;for(M t=h;;t=(t-1)&h){sub[j][k++]=t;if(!t)break;}
      Table used{},available{};
      for(M q:H)if(q!=h){int i=0;while(sub[j][i]!=int(q&h))++i;used[i]++;}
      for(auto [q,n]:cols){int i=0;while(sub[j][i]!=int(q&h))++i;available[i]+=n;}
      int maximum=0;for(int i=0;i<16;i++){int rank=popcount(unsigned(sub[j][i]));
        res[j][i]=(rank==4?0:rank==3?1:rank==2?3:rank==1?8:deep?9:20)-used[i];
        maximum+=min(res[j][i],available[i]);}
      if(maximum<required)return maximum;
   }
   while(total>=required){
      int best=0,root=-2;M key=0;
      for(M g=1;g<1024;g++)if(popcount(g)<=2){
        int cost=cap(g)-d[g];if(deep)cost=min(9,cost);
        int save=-cost;for(auto [q,n]:cols)if((q&g)==g)save+=n;
        if(save>best){best=save;root=-1;key=g;}
      }
      if(deep){int save=-6;for(auto [q,n]:cols)if(popcount(q)==3)save+=n;if(save>best){best=save;root=-3;}}
      for(int j=0;j<int(H.size());j++){
        Table sums{};for(auto [q,n]:cols){int i=0;while(sub[j][i]!=int(q&H[j]))++i;sums[i]+=n;}
        for(int i=0;i<16;i++){int save=sums[i]-res[j][i];if(save>best){best=save;root=j;key=sub[j][i];}}
      }
      if(!best)break;
      total-=best;erase_if(cols,[&](auto val){M q=val.first;return root==-3?popcount(q)==3:root==-1?(q&key)==key:(q&H[root])==key;});
   }
   return total;
 }
 void search(Bits can,Trace traces,const array<Bits,126>& edges,int need){
    ++nodes;if(!need){++leaves;
      bool no_empty=absolute(traces,false)>=38 && bound(traces,true,false)>=70;
      bool many_empty=absolute(traces,true)>=21 && bound(traces,true,true)>=21;
      if(no_empty||many_empty){remain++;cerr<<(no_empty?(many_empty?"both":"zero"):"ten");for(M h:H)cerr<<" "<<h;cerr<<endl;}
      return;
    }
    if(countbits(can)<need)return;
    if(H.size()>=16 && traces.count()<44u && absolute(traces,false)<38 && absolute(traces,true)<21){++prices;return;}
    if(traces.count()<43u&&bound(traces,false,true)<21&&bound(traces,false,false)<70){++prices;return;}
    if(traces.count()<18u&&H.size()>=14&&bound(traces,true,true)<21&&bound(traces,true,false)<70){++prices;return;}
    array<int,126> order{},color{};int n=0,k=0;
    for(Bits left=can;left;){++k;Bits cur=left;
      while(cur){int i=first(cur);Bits b=Bits(1)<<i;cur&=~b;left&=~b;cur&=~edges[i];order[n]=i;color[n++]=k;}
    }
    if(k<need){++colors;return;}
    Bits skip=0;
    if(H.size()<=14&&n>7){
      array<int,126> place{};place.fill(-1);for(int q=0;q<n;q++)place[order[q]]=q;
      for(auto& swap:swaps){
        M both=swap.a|swap.b;bool good=true;
        for(M h:H){M u=h&both;if(u!=0&&u!=both){good=false;break;}}
        if(!good)continue;
        for(int j=0;j<n;j++){int y=swap.image[order[j]];if(y<0||place[y]<0){good=false;break;}}
        if(!good)continue;
        for(int j=0;j<n;j++)if(place[swap.image[order[j]]]>j)skip|=Bits(1)<<order[j];
      }
    }
    for(int j=n-1;j>=0&&color[j]>=need;j--){
       int i=order[j];can&=~(Bits(1)<<i);if((skip>>i)&1)continue;M x=rows[i];bool ok=true;
       for(M s=x;s;s=(s-1)&x)if(d[s]>=cap(s)){ok=false;break;}
       if(!ok)continue;
       Bits nx=can&edges[i];if(countbits(nx)+1<need)continue;
       auto ne=edges;for(Bits z=nx;z;z&=z-1){int a=first(z);ne[a]&=~kill[i][a];}
       Trace nt=traces&~old[i];for(int p:taken)nt&=~deny[p][i];
       H.push_back(x);taken.push_back(i);update(x,1);
       search(nx,nt,ne,need-1);
       update(x,-1);taken.pop_back();H.pop_back();
    }
 }
 void go(Rows seed){
   H=seed;for(M x:H)update(x,1);
   for(M x=1;x<512;x++)if(popcount(x)==4&&(!fiber||(x&marked_row)!=fiber)){
     bool ok=true;for(M h:H){if(x==h||!(x&h)||flower(mark,x,h))ok=false;for(M r:H)if(r!=h&&flower(x,h,r))ok=false;}
     if(ok)rows.push_back(x);
   }
   for(int i=0;i<9;i++)for(int j=0;j<i;j++){
     M a=1u<<i,b=1u<<j,both=a|b;if(bool(mark&a)!=bool(mark&b))continue;
     bool good=true;for(M h:H){M u=h&both;if(u&&u!=both)good=false;}if(!good)continue;
     Swap sw{a,b};sw.image.fill(-1);
     for(int k=0;k<int(rows.size());k++){M x=rows[k],u=x&both,y=(!u||u==both)?x:(x^both);
       auto it=lower_bound(rows.begin(),rows.end(),y);
       if(it!=rows.end()&&*it==y)sw.image[k]=it-rows.begin();
     }
     swaps.push_back(sw);
   }
   for(M t=1;t<1024;t++)if(popcount(t)<=4&&(mark==512||popcount(t)>=2)){
     bool ok=true;for(M h:H){if(h==t)ok=false;for(M r:H)if(r!=h&&flower(t,h,r))ok=false;}
     if(ok)T.push_back(t);
   }
   for(int i=0;i<int(rows.size());i++){M x=rows[i];
    for(int k=0;k<int(T.size());k++)for(M h:H)if(flower(x,T[k],h))old[i].set(k);
    for(int a=0;a<int(rows.size());a++)if(a!=i){M y=rows[a];bool ok=(x&y)&&!flower(x,y,mark);
      for(M h:H)if(flower(x,y,h))ok=false;
      if(ok)adj[i]|=Bits(1)<<a;
      for(int b=0;b<int(rows.size());b++)if(b!=a&&b!=i&&flower(x,y,rows[b]))kill[i][a]|=Bits(1)<<b;
      for(int b=0;b<int(T.size());b++)if(flower(x,y,T[b]))deny[i][a].set(b);
    }
   }
   Bits can=(Bits(1)<<rows.size())-1;Trace live;for(int b=0;b<int(T.size());b++)live.set(b);
   search(can,live,adj,19-H.size());
 }
};
int main(int argc,char**argv){
 int m,id=-1;while(cin>>m){id++;M site=0,marked=0;if(argc==4&&string(argv[3])=="fiber")cin>>site>>marked;Rows h(m);for(M& x:h)cin>>x;
   if(id<stoi(argv[1])||id>stoi(argv[2]))continue;
   if(argc==3){if(m>8)continue;for(auto& x:h)x|=512;}
   Search work;if(argc==4&&string(argv[3])=="double")work.mark=768;work.fiber=site;work.marked_row=marked;work.go(h);
   cout<<id<<" "<<m<<" "<<work.nodes<<" "<<work.leaves<<" "<<work.prices<<" "<<work.remain<<" "<<work.highest<<endl;
 }
}
