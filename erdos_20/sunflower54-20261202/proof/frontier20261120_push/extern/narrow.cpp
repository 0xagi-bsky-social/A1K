// Complete exterior check for T true neighbors outside an intersecting twenty.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using M=uint64_t;
int r(int x){return popcount(unsigned(x));}
bool sf(int a,int b,int c){return (a&b)==(b&c)&&(b&c)==(a&c);}
struct Board{
 int v,t,N,limit,shore=20;vector<int> H,E,S,chosen;array<int,128>d{};
 array<array<M,35>,35> kill{},deny{};array<M,35> adj{},skip{};
 vector<array<int,35>> autos;unsigned long long nodes=0,surv=0;
 bool canonical(){
    int k=chosen.size();
    for(const auto& perm:autos){
       int low=100;for(int i:chosen)low=min(low,perm[i]);if(low<chosen[0])return false;if(low>chosen[0])continue;
       array<int,12> p{};for(int i=0;i<k;i++)p[i]=perm[chosen[i]];
       sort(p.begin(),p.begin()+k);if(lexicographical_compare(p.begin(),p.begin()+k,chosen.begin(),chosen.end()))return false;
    }
    return true;
 }
 int score(M live,int near){
   vector<pair<int,int>> C;int total=0;
   for(;live;live&=live-1){int ix=countr_zero(live),u=E[ix],j=r(u),cap=(j==1?16:j==2?6:2)-d[u];
     cap=min(cap,limit);if(d[u])cap=min(cap,j==1?8:j==2?3:1);
     if(cap>0){total+=cap;C.emplace_back(u,cap);}
   }
   if(total<N)return total;
   for(int idx:chosen){int h=H[idx];array<int,128> use{},avail{};
       for(int z:chosen)if(z!=idx)use[h&H[z]]++;
       for(auto [u,c]:C)avail[h&u]+=c;
       int ceiling=0;for(int b=h;b;b=(b-1)&h){int k=r(b);ceiling+=min(avail[b],(k==1?8:k==2?3:k==3?1:0)-use[b]);}
       if(ceiling<N)return ceiling;
   }
   if(!near)return total;
   while(total>=N){
     int best=0,core=0,hfix=0,crit=0;
     for(int s:S){
        int k=r(s);int cap=k==1?min(limit,16-d[s]):k==2?6-d[s]:limit;
        int th=k==1?1:k==2||k==3?2:3;
        int gain=-cap;for(auto [u,a]:C)if(r(u&s)>=th)gain+=a;
        if(gain>best){best=gain;core=s;hfix=0;crit=th;}
     }
     for(int b:chosen){int h=H[b];array<int,128> used{};
        for(int j:chosen)if(b!=j)used[H[j]&h]++;
        for(auto [u,c]:C)used[u&h]+=c;
        for(int a=h;a;a=(a-1)&h){int k=r(a);int gain=used[a]-(k==1?8:k==2?3:k==3?1:0);
           if(gain>best){best=gain;core=a;hfix=h;}
        }
     }
     if(!best)break;total-=best;
     erase_if(C,[&](auto x){return hfix?(x.first&hfix)==core:r(x.first&core)>=crit;});
   }
   return total;
 }
 void visit(M can,M live){
   int k=chosen.size(),need=t-k;nodes++;
   if(popcount(can)<need)return;
   if(k&&k<=4&&!canonical())return;
   if(k>=2&&score(live,need<=2)<N)return;
   if(!need){surv++;cerr<<v<<" "<<t;for(int i:chosen)cerr<<" "<<H[i];cerr<<"\n";return;}
   while(popcount(can)>=need){int i=countr_zero(can);can&=can-1;int h=H[i];bool legal=true;
     for(int s=h;s;s=(s-1)&h){int k=r(s);if(k<=3&&d[s]>=(k==3?2:k==2?6:16)){legal=false;break;}}
     if(!legal)continue;
     M a=can&adj[i],b=live&~skip[i];for(int j:chosen){a&=~kill[j][i];b&=~deny[j][i];}
     for(int s=h;s;s=(s-1)&h)d[s]++;chosen.push_back(i);visit(a,b);chosen.pop_back();for(int s=h;s;s=(s-1)&h)d[s]--;
   }
 }
 void run(){
   N=(shore==20?37:shore==19?36:34)-t;limit=20-t;int bound=1<<v;
   for(int s=1;s<bound;s++){int k=r(s);if(k==4)H.push_back(s);if((k>=2||t<=(shore==20?5:6))&&k<=3)E.push_back(s);if(k==1||k==2||k==3||k==5)S.push_back(s);}
   if(E.size()>64||H.size()>35||t>17)exit(2);
   vector<int> order(v);iota(order.begin(),order.end(),0);
   do{array<int,35> perm{};for(int i=0;i<int(H.size());i++){int s=0;for(int j=0;j<v;j++)if(H[i]>>j&1)s|=1<<order[j];perm[i]=lower_bound(H.begin(),H.end(),s)-H.begin();}autos.push_back(perm);}while(next_permutation(order.begin(),order.end()));
   for(int i=0;i<int(H.size());i++){int h=H[i];
     for(int l=0;l<int(E.size());l++)if(!(h&E[l]))skip[i]|=M(1)<<l;
     for(int j=0;j<int(H.size());j++)if(i!=j){int a=H[j];if(a&h)adj[i]|=M(1)<<j;
       for(int l=0;l<int(H.size());l++)if(i!=l&&j!=l&&sf(h,a,H[l]))kill[i][j]|=M(1)<<l;
       for(int l=0;l<int(E.size());l++)if(sf(h,a,E[l]))deny[i][j]|=M(1)<<l;
     }
   }
   visit((M(1)<<H.size())-1,(M(1)<<E.size())-1);
   cout<<v<<" "<<t<<" "<<H.size()<<" "<<E.size()<<" "<<nodes<<" "<<surv<<endl;
 }
};
int main(int argc,char**argv){for(int t=stoi(argv[2]);t<=stoi(argv[3]);t++){Board b;b.v=stoi(argv[1]);b.t=t;if(argc>4)b.shore=stoi(argv[4]);b.run();}}
