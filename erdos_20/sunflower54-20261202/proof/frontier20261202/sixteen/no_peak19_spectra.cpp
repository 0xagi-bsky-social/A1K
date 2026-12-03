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
using Four=array<int,4>;using Counts=array<int,10>;using Row=array<int,15>;using Star=array<int,18>;
int main(int argc,char**argv){assert(argc==7);int v=stoi(argv[1]);ifstream tk(argv[2]),links(argv[3]),raw(argv[4],ios::binary),eights(argv[5]);ofstream out(argv[6]);assert(tk&&links&&raw&&eights&&out);
 map<Four,int>id;Four t;while(tk>>t[0]>>t[1]>>t[2]>>t[3])id[t]=id.size();int pad=id.size();set<int>keep;for(int i;eights>>i;)keep.insert(i);set<int> high{11,17,20,21,23,24,31,32,33,34,35};
 ifstream permitted("domain55.txt");assert(permitted);map<vector<int>,int> admissible;int dd,mm;
 while(permitted>>dd>>mm){vector<int> literals(dd);for(int& t:literals)permitted>>t;admissible[literals]=mm;}
 const int limit=12312,base=12210;set<Star>S;int seven=0,sixteen=0;
 for(string line;getline(links,line);){istringstream in(line);int d;in>>d;if(d<7||d>16)continue;vector<int>K(d);int u=0;for(int&r:K){in>>r;u|=r;}
  if(d==7&&!keep.count(seven++))continue;if(d==16&&!high.count(sixteen++))continue;
  if(d<16){auto sorted=K;sort(sorted.begin(),sorted.end());if(!admissible.at(sorted))continue;}if(bit_width(unsigned(u))>=v)continue;Star s;s.fill(pad);s[0]=d-7;s[1]=0;int j=2;
  for(int r:K){Four t0{d,0,0,0};int h=1,z=0,b=0;for(int m=r;m;m&=m-1){int e=m&-m;for(int f:K)if(f!=r)t0[h]+=int((f&r)==e)+4*int((f&r)==(r^e));++h;}
   for(int f:K){int n=popcount(unsigned(r&f));z+=n==0;b+=n==2;}s[1]+=3*(d+z)-b;sort(t0.begin()+1,t0.end());s[j++]=id.at(t0);}
  sort(s.begin()+2,s.end());S.insert(s);}
 vector<Star>stars(S.begin(),S.end());S.clear();set<Row>R;array<uint8_t,16>c;
 while(raw.read(reinterpret_cast<char*>(c.data()),16)){Four D{};for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)D[i]+=c[m];if(*min_element(D.begin(),D.end())<7)continue;
  if(c[0]>19||(c[0]==19&&count(D.begin(),D.end(),16))||count(D.begin(),D.end(),16)>1)continue;Row r{};r[0]=19-c[0];bool yes=true;for(int i=0;i<4;i++){Four a{D[i],0,0,0};r[5+D[i]-7]++;int h=1,g=2*c[0];
   for(int j=0;j<4;j++)if(i!=j){g+=c[1<<j];int p=(1<<i)|(1<<j),co=0;for(int m=0;m<16;m++)if((m&p)==p)co+=c[m];yes&=D[i]+D[j]>=max(19,16+co);a[h++]=c[p]+4*c[15^(1<<j)];}yes&=g<=59;sort(a.begin()+1,a.end());r[1+i]=id.at(a);}
   if(yes){sort(r.begin()+1,r.begin()+5);R.insert(r);}}
 vector<Row>rows(R.begin(),R.end());R.clear();Counts P{};int nprof=0,nlive=0,nd=0;
 array<vector<int>,10> bygrade;
 for(int j=0;j<int(stars.size());j++)bygrade[stars[j][0]].push_back(j);
 map<array<int,10>,vector<int>> grouped;for(int j=0;j<int(rows.size());j++){
     array<int,10> h;for(int d=0;d<10;d++)h[d]=rows[j][5+d];grouped[h].push_back(j);}
 const int skip=0;auto screen=[&](){
  nprof++;if(nprof%250==0)cerr<<"screened "<<nprof-1<<" surviving "<<nlive<<endl;
  vector<int>s,r,cost(stars.size());for(int d=0;d<10;d++)if(P[d])s.insert(s.end(),bygrade[d].begin(),bygrade[d].end());
  for(auto& [g,indices]:grouped){bool ok=true;for(int j=0;j<10;j++)if(g[j]>P[j])ok=false;if(ok)r.insert(r.end(),indices.begin(),indices.end());}
  int rep=0,upper,delta;
  for(;;){int sz=s.size(),rz=r.size();if(!sz||!rz)return;rep++;
   Counts cap;cap.fill(-100000);for(int i:s)cap[stars[i][0]]=max(cap[stars[i][0]],stars[i][1]);upper=0;for(int j=0;j<10;j++)upper+=P[j]*cap[j];if(upper<limit)return;
   delta=(upper-base)/6;if(!(delta%2))--delta;assert(delta>=3);
   erase_if(s,[&](int i){return upper-cap[stars[i][0]]+stars[i][1]<limit;});
   vector<char>valid(pad+1);for(int i:s)for(int j=2;j<18;j++)valid[stars[i][j]]=1;
   erase_if(r,[&](int i){return rows[i][0]>delta||any_of(rows[i].begin()+1,rows[i].begin()+5,[&](int t){return !valid[t];});});if(r.empty())return;
   vector<int>minimum(pad+1,100);minimum[pad]=0;for(int i:r)for(int j=1;j<=4;j++)minimum[rows[i][j]]=min(minimum[rows[i][j]],rows[i][0]);
   for(int i:s){cost[i]=0;for(int j=2;j<18;j++)cost[i]+=minimum[stars[i][j]];}
   erase_if(s,[&](int i){return cost[i]>delta;});cap.fill(-100000);
   for(int i:s){auto& k=stars[i];cap[k[0]]=max(cap[k[0]],2*k[1]-3*cost[i]);}int B=0;for(int j=0;j<10;j++)B+=P[j]*cap[j];if(B<2*base)return;
   erase_if(s,[&](int i){return B-cap[stars[i][0]]+2*stars[i][1]-3*cost[i]<2*base;});
   if(int(s.size())==sz&&int(r.size())==rz)break;
  }
  nlive++;nd=max(nd,delta);for(int x:P)out<<x<<' ';out<<s.size()<<' '<<r.size()<<' '<<delta<<' '<<rep<<endl;
 };
 auto go=[&](auto&&self,int g,int left,int sum)->void{if(g==9){P[g]=left;if(left==1&&sum==16)screen();return;}
  for(int n=0;n<=left;n++){int L=left-n,Z=sum-n*(g+7);if((g+8)*L>Z||16*L<Z)continue;P[g]=n;self(self,g+1,L,Z);}};
 cout<<"support "<<v<<" stars "<<stars.size()<<" rows "<<rows.size()<<endl;go(go,0,v,220);cout<<"support "<<v<<" profiles "<<nprof<<" survivor profiles "<<nlive<<" largest deficiency "<<nd<<endl;
}
