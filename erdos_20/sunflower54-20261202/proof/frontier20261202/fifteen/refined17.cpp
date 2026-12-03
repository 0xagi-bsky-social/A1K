#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <unordered_set>
#include <vector>
using namespace std;
using Four=array<int,4>;using Star=array<int,17>;
int main(int argc,char**argv){
 assert(argc==5);ifstream tk(argv[1]),cat(argv[2]),raw(argv[3],ios::binary);ofstream out(argv[4],ios::binary);assert(tk&&cat&&raw&&out);
 map<Four,int> ids;Four a;while(tk>>a[0]>>a[1]>>a[2]>>a[3])ids[a]=ids.size();
 // The interface of two points is a graph of maximum degree two and matching number at most two.
 // Enumerate all its possible connectivity labels given one distinguished edge.
 int poss[7][3][3]{};vector<pair<int,int>> pairs;for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)pairs.emplace_back(i,j);
 for(int mask=1;mask<(1<<15);mask++){int k=popcount(unsigned(mask));if(k>6)continue;array<int,6> adj{};vector<int> edges;int all=0;
  for(int z=mask;z;z&=z-1){auto [i,j]=pairs[countr_zero(unsigned(z))];adj[i]|=1<<j;adj[j]|=1<<i;int e=(1<<i)|(1<<j);edges.push_back(e);all|=e;}
  if(any_of(adj.begin(),adj.end(),[](int a){return popcount(unsigned(a))>2;}))continue;
  bool bad=false;for(int a:edges)for(int b:edges)if(!(a&b))for(int c:edges)if(!((a|b)&c))bad=true;if(bad)continue;
  int seen=edges[0];for(int t=0;t<6;t++)for(int i=0;i<6;i++)if(seen>>i&1)seen|=adj[i];int flag=(seen!=all)?1:0;
  for(auto e:edges){int i=countr_zero(unsigned(e)),j=bit_width(unsigned(e))-1,di=popcount(unsigned(adj[i])),dj=popcount(unsigned(adj[j]));poss[k][di][dj]|=1<<flag;poss[k][dj][di]|=1<<flag;}
 }
 const int pad=4*ids.size();assert(pad<8192);set<Star> S;vector<char>exists(pad+1);exists[pad]=1;
 for(string line;getline(cat,line);){istringstream in(line);int d;in>>d;if(d<9||d>15)continue;vector<int> k(d);int all=0;for(int&r:k){in>>r;all|=r;}if(bit_width(unsigned(all))>=17)continue;
 array<int,16>disc{};for(int j=0;j<16;j++){int seen=0,allv=0;for(int r:k)if(r>>j&1){int e=r^(1<<j);if(!seen)seen=e;allv|=e;}for(int h=0;h<6;h++)for(int r:k)if(r>>j&1&&(seen&r))seen|=r^(1<<j);disc[j]=seen!=allv;}
 Star st;st.fill(pad);st[0]=d-8;st[1]=0;int at=2;for(int r:k){Four t{d,0,0,0};int n=1,cnt=0,w=3*d;
  for(int b=r;b;b&=b-1){int bit=b&-b,j=countr_zero(unsigned(bit)),tag=0;for(int f:k)if(f!=r)tag+=int((r&f)==bit)+4*int((r&f)==(r^bit));t[n++]=tag;cnt+=disc[j];}
  for(int f:k){int p=popcount(unsigned(f&r));w+=p==0?3:p==2?-1:0;}st[1]+=w;sort(t.begin()+1,t.end());st[at]=ids.at(t)*4+cnt;exists[st[at++]]=1;}
 sort(st.begin()+2,st.end());S.insert(st);}
 unordered_set<uint64_t> rows;array<uint8_t,16> c;int rawN=0;
 while(raw.read(reinterpret_cast<char*>(c.data()),16)){if(c[0]>19)continue;Four D{};for(int i=0;i<4;i++)for(int j=0;j<16;j++)if(j>>i&1)D[i]+=c[j];
  if(*min_element(D.begin(),D.end())<9||count(D.begin(),D.end(),15)>1)continue;
  Four t0{};int flags[4][4]{};bool ok=true;for(int i=0;i<4;i++){Four t{D[i],0,0,0};int g=2*c[0],n=1;
   for(int j=0;j<4;j++)if(i!=j){int b=(1<<i)|(1<<j),co=0,ext[2],n0=0;for(int z=0;z<16;z++)if((z&b)==b)co+=c[z];for(int a=0;a<4;a++)if(!(b>>a&1))ext[n0++]=a;
    int d1=c[b|(1<<ext[0])]+1,d2=c[b|(1<<ext[1])]+1;assert(co<=6&&d1<=2&&d2<=2);flags[i][j]=poss[co][d1][d2];ok&=D[i]+D[j]>=max(19,16+co)&&flags[i][j];g+=c[1<<j];t[n++]=c[b]+4*c[15^(1<<j)];}
   ok&=g<=60;sort(t.begin()+1,t.end());t0[i]=4*ids.at(t);}
  if(!ok)continue;rawN++;vector<pair<int,int>>amb;for(int i=0;i<4;i++)for(int j=0;j<i;j++){int flag=flags[i][j];if(flag==2){++t0[i];++t0[j];}if(flag==3)amb.emplace_back(i,j);}
  for(int m=0;m<(1<<amb.size());m++){Four tt=t0;for(int b=m;b;b&=b-1){auto [i,j]=amb[countr_zero(unsigned(b))];tt[i]++;tt[j]++;}
   if(any_of(tt.begin(),tt.end(),[&](int x){return !exists[x];}))continue;
   sort(tt.begin(),tt.end());uint64_t key=19-c[0];for(int x:tt)key=(key<<13)|x;rows.insert(key);}
 }
 array<int,3>head{pad,int(S.size()),int(rows.size())};out.write(reinterpret_cast<const char*>(head.data()),sizeof(head));for(auto st:S)out.write(reinterpret_cast<const char*>(st.data()),sizeof(st));
 for(uint64_t key:rows)out.write(reinterpret_cast<const char*>(&key),sizeof(key));cout<<"star states "<<S.size()<<" row states "<<rows.size()<<" raw physical records "<<rawN<<" padding "<<pad<<endl;
}
