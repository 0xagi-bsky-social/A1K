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
using M=unsigned;using Bits=__uint128_t;using Trace=bitset<175>;using Rows=vector<M>;
int first(Bits x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
int countbits(Bits x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
bool flower(M a,M b,M c){return (a&b)==(a&c)&&(a&c)==(b&c);}
int cap(M s){constexpr int caps[]={0,16,6,2,1};return caps[popcount(s)];}
struct Search{
 M mark=512,fiber=0,marked_row=0;int end=28;
 Rows H,rows,T;array<int,1024>d{};
 array<array<Bits,126>,126> kill{};
 array<array<Trace,126>,126> deny{};
 array<Bits,126> adj{};
 array<Trace,126> old{};
 struct Swap {M a,b;array<int,126> image;};vector<Swap> swaps;
 vector<int> taken;
 long long nodes=0,leaves=0,remain=0,colors=0,prices=0;int highest=0;
 void update(M x,int a){for(M u=x;u;u=(u-1)&x)d[u]+=a;}
 int bound(const Trace& live,bool full){
    struct Column {M a;int count;};vector<Column> cols;
    int total=0,doubles=0;
    for(int i=live._Find_first();i<int(T.size());i=live._Find_next(i)){
       M t=T[i];int k=popcount(t),u=cap(t)-d[t];
       int meeting=0;for(M h:H)meeting+=bool(h&t);
       u=min(u,20-meeting);
       if(d[t])u=min(u,k==1?8:k==2?3:1);
       if(u>0){cols.push_back({t,u});total+=u;if(k==2)doubles+=u;}
    }
    if(mark!=512&&doubles<2)return 0;
    if(total<end)return total;
    // The fibers of any one H row form a partition of trace columns.
    // Even the best of these single partitions is a valid partial cover.
    for(M h:H){
       int used[16]{},available[16]{},ss[16]{},i=0;
       for(M v=h;;v=(v-1)&h){ss[i++]=v;if(!v)break;}
       for(M other:H)if(other!=h){int j=0;while(ss[j]!=(h&other))++j;++used[j];}
       for(auto c:cols){int j=0;while(ss[j]!=(h&c.a))++j;available[j]+=c.count;}
       int value=0;for(int j=1;j<16;++j){
         int k=popcount(unsigned(ss[j]));
         value+=min(available[j],(k==0?19:k==1?8:k==2?3:1)-used[j]);
       }
       if(value<end)return value;
    }
    if(!full)return total;
    // Test each possible number t of outsiders avoiding all ten sites.
    bool possible=false;
    for(int t=1;t<=10 && !possible;++t){
      int need=38-t; bool good=true;
      for(M h:H){
        array<int,1024> room{},avail{};
        for(M u=h;;u=(u-1)&h){int k=popcount(u);room[u]=k==4?0:k==3?1:k==2?3:k==1?8:20-t;if(!u)break;}
        for(M a:H)if(a!=h)--room[a&h];for(auto c:cols)avail[c.a&h]+=c.count;
        int upper=0;for(M u=h;;u=(u-1)&h){upper+=min(room[u],avail[u]);if(!u)break;}
        if(upper<need){good=false;break;}
      }
      if(good)possible=true;
    }
    if(!possible)return 0;
    // Pay a common capacity for a chosen codegree or for an intersection
    // fiber at a fixed member. Removing the paid columns yields a cover.
    while(total>=end){
       int best=0;M key=0,root=0;
       for(M s=1;s<1024;s++)if(popcount(s)<=2){
         int gain=d[s]-cap(s);for(auto col:cols)if((col.a&s)==s)gain+=col.count;
         if(gain>best){best=gain;key=s;root=0;}
       }
       for(M h:H){
         int spent[1024]{},pot[1024]{};
         for(M other:H)if(other!=h)++spent[h&other];
         for(auto col:cols)pot[h&col.a]+=col.count;
         for(M t=h;;t=(t-1)&h){int k=popcount(t);
            if(k<4){int gain=pot[t]+spent[t]-(k==0?19:k==1?8:k==2?3:1);
              if(gain>best){best=gain;key=t;root=h;}}
            if(!t)break;
         }
       }
       if(!best)break;
       total-=best;erase_if(cols,[&](auto c){return root?(c.a&root)==key:(c.a&key)==key;});
    }
    return total;
 }
 void search(Bits can,Trace traces,const array<Bits,126>& edges,int need){
    ++nodes;if(!need){++leaves;int b=bound(traces,true);highest=max(highest,b);
      if(b>=end){remain++;cerr<<"survives";for(M h:H)cerr<<" "<<h;cerr<<endl;}
      return;
    }
    if(countbits(can)<need)return;
    if(traces.count()<43u&&bound(traces,false)<end){++prices;return;}
    if(traces.count()<18u && H.size()>=14&&bound(traces,true)<end){++prices;return;}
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
   for(M t=1;t<1024;t++)if(popcount(t)<=3&&(mark==512||popcount(t)>=2)){
     bool ok=true;for(M h:H)for(M r:H)if(r!=h&&flower(t,h,r))ok=false;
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
