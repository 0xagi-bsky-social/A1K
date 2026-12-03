// Simultaneous labeling of the three actual partners in every row of the chosen complete 15-star.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <set>
#include <vector>
using namespace std;
using Triple=array<int,3>;using Hist=array<int,9>;using Domains=array<int,17>;
struct Row{Triple sites;int ports;};
struct Weights{long long nodes=0;long long limit;};
int cap(int sum){int n=0;for(int b:{19,20,20,21,22,23})n+=sum>=b;return n;}
vector<Triple> patterns[16*512];
vector<Hist> inventories(int h){
 vector<Hist> out;Hist counts{};counts[0]=h-1;
 auto generate=[&](auto&&self,int a,int n,int loss)->void{
  if(a==9){if(!n&&!loss)out.push_back(counts);return;}
  for(int i=0;i<=n&&i*a<=loss;i++){counts[a]=i;self(self,a+1,n-i,loss-a*i);}
 };
 generate(generate,1,18-h,46);return out;
}
struct Star{
 int center=0,weight=0;
 vector<Row> rows;array<int,17> degree{};array<array<int,17>,17> pair{};
 Star(const vector<int>& f){
  center=f.size();for(int r:f){int u=0,q=0;for(int w:f){u+=!(r&w);q+=popcount(unsigned(r&w))==2;}weight+=3*(center+u)-q;}
  for(int r:f){Row row{};int k=0;for(int z=r;z;z&=z-1){int b=z&-z,j=countr_zero(unsigned(b));degree[j]++;row.sites[k++]=j;
    int cell=0;for(int t:f)if(t!=r){cell+=(r&t)==b;cell+=4*((r&t)==(r^b));}
    row.ports=8*row.ports+cell;
   }
   for(int i:row.sites)for(int j:row.sites)if(i!=j)pair[i][j]++;
   assert(k==3);row.ports+=512*center;rows.push_back(row);
  }
 }
 int solve(Domains dom,const Hist& hist,Weights& work,Domains& result)const{
  if(++work.nodes>work.limit)return -1;
  if(find(dom.begin(),dom.end(),0)!=dom.end())return 0;
  while(true){
   bool modified=false;
   auto filter=[&](int i,int mask){int a=dom[i]&mask;if(a!=dom[i])modified=true;return dom[i]=a;};
   for(int a=0;a<9;a++){int v=1<<a,possible=0,forced=0;
    for(int ds:dom){possible+=bool(ds&v);forced+=ds==v;}
    if(possible<hist[a]||forced>hist[a])return 0;
    if(forced==hist[a])for(int i=0;i<17;i++)if(dom[i]!=v&&!filter(i,~v))return 0;
    if(possible==hist[a])for(int i=0;i<17;i++)if(dom[i]&v)if(!filter(i,v))return 0;
   }
   for(auto& r:rows){Triple supports{};auto pos=r.sites;
    for(auto cand:patterns[r.ports])if((dom[pos[0]]&cand[0])&&(dom[pos[1]]&cand[1])&&(dom[pos[2]]&cand[2])){
     for(int j=0;j<3;j++)supports[j]|=cand[j];
    }
    for(int j=0;j<3;j++)if(!filter(pos[j],supports[j]))return 0;
   }
   for(int i=0;i<17;i++)for(int j=0;j<i;j++)if(pair[i][j]){
    int am=countr_zero(unsigned(dom[i])),bm=countr_zero(unsigned(dom[j]));
    int ia=0,ib=0;for(int x=0;x<9;x++){if(pair[i][j]<=cap(30-am-x))ib|=1<<x;if(pair[i][j]<=cap(30-bm-x))ia|=1<<x;}
    if(!filter(i,ia)||!filter(j,ib))return 0;
   }
   if(!modified)break;
  }
  int idx=-1;for(int i=0;i<17;i++)if(popcount(unsigned(dom[i]))>1){
   if(idx<0||std::pair<int,int>{popcount(unsigned(dom[i])),-degree[i]}<std::pair<int,int>{popcount(unsigned(dom[idx])),-degree[idx]})idx=i;
  }
  if(idx<0){result=dom;return 1;}
  for(int k=dom[idx];k;k&=k-1){auto next=dom;next[idx]=k&-k;int v=solve(next,hist,work,result);if(v)return v;}
  return 0;
 }
};
int main(int argc,char**argv){
 if(argc!=11)return 2;ifstream tables(argv[1]),links("all_links.txt"),tokens("../../frontier20261120_push/next/tokens.txt");
 ofstream out(argv[2]);assert(tables&&links&&tokens&&out);Hist hist{};
 for(int d=8;d<=15;d++)hist[15-d]=stoi(argv[d-5]);
 map<array<int,4>,int> ix;for(int d,a,b,c;tokens>>d>>a>>b>>c;)ix.emplace(array<int,4>{d,a,b,c},ix.size());
 int port,loss;while(tables>>port>>loss){Triple t{};for(int i=2;i>=0;i--){t[i]=1<<(loss%9);loss/=9;}patterns[port].push_back(t);}
 int raw=0,possible=0,cut=0,eights=-1;set<vector<int>> records;
 for(string l;getline(links,l);){istringstream in(l);int d;in>>d;if(d==8)eights++;
  if(d<8||d>15||!hist[15-d])continue;
  if(d==8 && eights!=563&&eights!=587&&eights!=1294&&eights!=1602&&eights!=6940)continue;
  vector<int> f;int used=0;for(int y;in>>y;){f.push_back(y);used|=y;}if(bit_width(unsigned(used))>=18)continue;
  auto counts=hist;counts[15-d]--;Star st(f);Domains dom{},result{};
  for(int i=0;i<17;i++)for(int a=0;a<9;a++)if(counts[a]&&cap(d+15-a)>=st.degree[i])dom[i]|=1<<a;
  Weights w{0,4000};raw++;int v=st.solve(dom,counts,w,result);if(!v)continue;possible++;cut+=v<0;
  vector<int> k{d,st.weight};for(auto row:st.rows){int c=row.ports%512;array<int,4> tok{d,c/64,(c/8)%8,c%8};sort(tok.begin()+1,tok.end());k.push_back(ix.at(tok));}
  sort(k.begin()+2,k.end());records.insert(k);
 }
 for(auto&k:records){for(int x:k)out<<x<<' ';out<<'\n';}
 cout<<"physical roots tested "<<raw<<" retained "<<possible<<" including search limits "<<cut<<" exact token signatures "<<records.size()<<endl;
}