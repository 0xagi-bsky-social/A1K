#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using Vec=vector<int>;
int graph(const Vec& k,int j){Vec e,out;for(int r:k)if(r>>j&1)e.push_back(r^(1<<j));
 while(!e.empty()){int used=e.back(),n=0;for(bool again=true;again;){again=false;for(int i=int(e.size())-1;i>=0;i--)if(used&e[i]){used|=e[i];e.erase(e.begin()+i);++n;again=true;}}out.push_back(8*popcount(unsigned(used))+n);}
 sort(out.begin(),out.end());int id=0;for(int x:out)id=id*64+x;return id;}
int main(int argc,char**argv){assert(argc==4);int v=stoi(argv[1]);ifstream cat(argv[2]);ofstream out(argv[3]);assert(cat&&out);
 set<Vec> data;
 for(string line;getline(cat,line);){istringstream in(line);int d;in>>d;if(d<8||d>15)continue;Vec k(d),charge(d);int used=0;for(int& r:k){in>>r;used|=r;}if(bit_width(unsigned(used))>=v)continue;
  array<int,17>g{},mask{};int links=0,w=0;
  for(int i=0;i<d;i++){int a=0,b=0;for(int r:k){int n=popcount(unsigned(k[i]&r));a+=n==0;b+=n==2;}
   links+=b;int wi=3*(d+a)-b;w+=wi;charge[i]=wi;for(int b=k[i];b;b&=b-1)mask[countr_zero(unsigned(b))]|=1<<i;}
  for(int i=0;i<v-1;i++)g[i]=graph(k,i);
  bool peak=d==15;int take=4-int(peak);
  auto choose=[&](auto&& go,int start,int left,int points,int covered,int repeated,int c)->void{
   if(!left){int zero=((1<<d)-1)^covered;if(peak&&(c<2||c>3)||!peak&&popcount(unsigned(zero))>1)return;
    int w0=0,w2=0,h2=peak?c:popcount(unsigned(repeated));
    for(int i=0;i<d;i++){if(!peak&&(zero>>i&1))w0+=charge[i];if((peak?covered:repeated)>>i&1)w2+=charge[i];}
    Vec row{d,w,links/2,peak?0:int(popcount(unsigned(zero))),h2,w0,w2};Vec tags;
    for(int j=0;j<v-1;j++)if(bool(points>>j&1)!=peak)tags.push_back(g[j]);sort(tags.begin(),tags.end());row.insert(row.end(),tags.begin(),tags.end());data.insert(row);return;}
   bool zeroUsed=false;
   for(int i=start;i+left<=v-1;i++){int s=mask[i];if(!s&&zeroUsed)continue;if(!s)zeroUsed=true;
    if(peak&&(popcount(unsigned(s))>1||(s&covered)))continue;
    if(!peak){if(s&repeated)continue;bool ok=true;for(int b=points;b;b&=b-1)if(popcount(unsigned(s&mask[countr_zero(unsigned(b))]))>1)ok=false;if(!ok)continue;}
    go(go,i+1,left-1,points|(1<<i),covered|s,repeated|(covered&s),c+bool(s));}
  };choose(choose,0,take,0,0,0,0);
 }
 for(auto& t:data){for(int n:t)out<<n<<' ';out<<'\n';}cout<<v<<" signatures "<<data.size()<<endl;
}
