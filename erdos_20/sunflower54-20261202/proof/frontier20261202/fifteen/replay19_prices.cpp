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
#include <vector>
using namespace std;
using Four=array<int,4>;using Counts=array<int,8>;using Row=array<int,13>;using Star=array<int,17>;
int main(int argc,char**argv){assert(argc==8);int v=stoi(argv[1]);ifstream tk(argv[2]),links(argv[3]),raw(argv[4],ios::binary),eights(argv[5]);ofstream out(argv[6]);assert(tk&&links&&raw&&eights&&out);
 map<Four,int>id;Four t;while(tk>>t[0]>>t[1]>>t[2]>>t[3])id[t]=id.size();int pad=id.size();set<int>keep;for(int i,z,n;eights>>i>>z>>n;)if(z)keep.insert(i);
 const int limit=12216,base=12210;set<Star>S;int eight=0;
 for(string line;getline(links,line);){istringstream in(line);int d;in>>d;if(d<9||d>15)continue;vector<int>K(d);int u=0;for(int&r:K){in>>r;u|=r;}
  if(d==8&&!keep.count(eight++))continue;if(bit_width(unsigned(u))>=v)continue;Star s;s.fill(pad);s[0]=d-8;s[1]=0;int j=2;
  for(int r:K){Four t0{d,0,0,0};int h=1,z=0,b=0;for(int m=r;m;m&=m-1){int e=m&-m;for(int f:K)if(f!=r)t0[h]+=int((f&r)==e)+4*int((f&r)==(r^e));++h;}
   for(int f:K){int n=popcount(unsigned(r&f));z+=n==0;b+=n==2;}s[1]+=3*(d+z)-b;sort(t0.begin()+1,t0.end());s[j++]=id.at(t0);}
  sort(s.begin()+2,s.end());S.insert(s);}
 vector<Star>stars(S.begin(),S.end());S.clear();set<Row>R;array<uint8_t,16>c;
 while(raw.read(reinterpret_cast<char*>(c.data()),16)){Four D{};for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)D[i]+=c[m];if(*min_element(D.begin(),D.end())<9||c[0]>19)continue;
  Row r{};r[0]=19-c[0];assert(r[0]>=0);bool yes=true;for(int i=0;i<4;i++){Four a{D[i],0,0,0};r[5+D[i]-8]++;int h=1,g=2*c[0];
   for(int j=0;j<4;j++)if(i!=j){g+=c[1<<j];int p=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&p)==p)co+=c[m];yes&=D[i]+D[j]>=max(19,16+co)&&!(D[i]==15&&D[j]==15&&co>1);a[h++]=c[p]+4*c[15^(1<<j)];}yes&=g<=60;sort(a.begin()+1,a.end());r[1+i]=id.at(a);}
   if(yes){sort(r.begin()+1,r.begin()+5);R.insert(r);}}
 vector<Row>rows(R.begin(),R.end());R.clear();Counts P{};int nprof=0,nlive=0,nd=0;
 struct Certificate {long long scale,eta,upper;map<int,long long>price;};map<Counts,Certificate> cert;
 ifstream ff(argv[7]);assert(ff);int signedCount=0,unresolved=0,nj;
 while(ff>>nj){assert(nj==8);Counts key;for(int& x:key)ff>>x;Certificate c;int ne;ff>>c.scale>>c.eta>>c.upper>>ne;for(int j=0;j<ne;j++){int i;long long w;ff>>i>>w;c.price[i]=w;}assert(ff);assert(!cert.count(key));cert[key]=c;}
 auto screen=[&](){
  nprof++;vector<int>s,r,cost(stars.size());for(int i=0;i<int(stars.size());i++)if(P[stars[i][0]])s.push_back(i);
  for(int i=0;i<int(rows.size());i++){bool ok=true;for(int j=0;j<8;j++)if(rows[i][j+5]>P[j])ok=false;if(ok)r.push_back(i);}
  int rep=0,upper,delta;
  for(;;){int sz=s.size(),rz=r.size();if(!sz||!rz)return;rep++;
   Counts cap;cap.fill(-100000);for(int i:s)cap[stars[i][0]]=max(cap[stars[i][0]],stars[i][1]);upper=0;for(int j=0;j<8;j++)upper+=P[j]*cap[j];if(upper<limit)return;
   delta=(upper-base)/6;if(!(delta%2))--delta;assert(delta>=1);
   erase_if(s,[&](int i){return upper-cap[stars[i][0]]+stars[i][1]<limit;});
   vector<char>valid(pad+1);for(int i:s)for(int j=2;j<17;j++)valid[stars[i][j]]=1;
   erase_if(r,[&](int i){return rows[i][0]>delta||any_of(rows[i].begin()+1,rows[i].begin()+5,[&](int t){return !valid[t];});});if(r.empty())return;
   vector<int>minimum(pad+1,100);minimum[pad]=0;for(int i:r)for(int j=1;j<=4;j++)minimum[rows[i][j]]=min(minimum[rows[i][j]],rows[i][0]);
   for(int i:s){cost[i]=0;for(int j=2;j<17;j++)cost[i]+=minimum[stars[i][j]];}
   erase_if(s,[&](int i){return cost[i]>delta;});cap.fill(-100000);
   for(int i:s){auto& k=stars[i];cap[k[0]]=max(cap[k[0]],2*k[1]-3*cost[i]);}int B=0;for(int j=0;j<8;j++)B+=P[j]*cap[j];if(B<2*base)return;
   erase_if(s,[&](int i){return B-cap[stars[i][0]]+2*stars[i][1]-3*cost[i]<2*base;});
   if(int(s.size())==sz&&int(r.size())==rz)break;
  }
  nlive++;nd=max(nd,delta);
  auto it=cert.find(P);if(it==cert.end()){unresolved++;}else{
   auto& C=it->second;assert(C.eta<=C.scale&&C.scale>0);array<long long,8> maxs;maxs.fill(-(1ll<<60));long long maxr=-(1ll<<60),value=6*C.eta;
   for(int i:s){auto& k=stars[i];long long a=C.scale*k[1];for(int j=2;j<2+8+k[0];j++)a-=C.price[k[j]];maxs[k[0]]=max(maxs[k[0]],a);}
   for(int i:r){auto& k=rows[i];long long a=-6*C.eta*k[0];for(int j=1;j<=4;j++)a+=C.price[k[j]];maxr=max(maxr,a);}value+=55*maxr;
   for(int j=0;j<8;j++)if(P[j]){assert(maxs[j]>-(1ll<<50));value+=P[j]*maxs[j];}
   assert(value==C.upper&&value<12216*C.scale);signedCount++;}for(int x:P)out<<x<<' ';out<<s.size()<<' '<<r.size()<<' '<<delta<<' '<<rep<<'\n';
 };
 auto go=[&](auto&&self,int g,int left,int sum)->void{if(g==7){P[g]=left;if(left>=1&&left<=3&&sum==15*left)screen();return;}
  for(int n=0;n<=left;n++){int L=left-n,Z=sum-n*(g+8);if((g+9)*L>Z||15*L<Z)continue;P[g]=n;self(self,g+1,L,Z);}};
 cout<<"support "<<v<<" stars "<<stars.size()<<" rows "<<rows.size()<<endl;go(go,1,v,220);cout<<"support "<<v<<" profiles "<<nprof<<" survivor profiles "<<nlive<<" largest deficiency "<<nd<<" signed certificates "<<signedCount<<" unresolved "<<unresolved<<endl;assert(signedCount==int(cert.size()));
}
