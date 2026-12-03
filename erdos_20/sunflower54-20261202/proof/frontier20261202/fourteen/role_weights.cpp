#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
#include <array>
using namespace std;
int graph(const vector<int>& K,int y){
 vector<int> a,c;for(int r:K)if(r>>y&1)a.push_back(r^(1<<y));
 while(!a.empty()){int m=a.back(),l=1;a.pop_back();
   auto find=[&](){return find_if(a.begin(),a.end(),[&](int e){return bool(e&m);});};
   for(auto i=find();i!=a.end();i=find()){m|=*i;l++;a.erase(i);}
   c.push_back(8*popcount(unsigned(m))+l);}
 sort(c.begin(),c.end());int id=0;for(int z:c)id=64*id+z;return id;
}
int main(int argc,char**argv){
 assert(argc==3);int v=stoi(argv[1]);ifstream in(argv[2]);set<array<int,4>> res;
 for(string l;getline(in,l);){istringstream s(l);int d,e; s>>d;if(d<9||d>14)continue;
 vector<int>K;unsigned support=0;while(s>>e){K.push_back(e);support|=e;}
 if(bit_width(support)>=unsigned(v))continue;int W=0;vector<int>B;for(int e:K){
 int b=3*d;for(int t:K)b+=3*int(!(e&t))-int(popcount(unsigned(e&t))==2);B.push_back(b);W+=b;}
 for(int y=0;y<v-1;y++){int m=0;for(int j=0;j<d;j++)if(K[j]>>y&1)m+=B[j];
 res.insert({graph(K,y),d,W,m});}}
 for(auto[k,d,w,m]:res)cout<<k<<' '<<d<<' '<<w<<' '<<m<<'\n';
}
