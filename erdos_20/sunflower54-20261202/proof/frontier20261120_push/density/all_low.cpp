#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

using std::vector;
using Mask=uint32_t;
using Key=std::basic_string<uint16_t>;
int pop(Mask a){return std::popcount(a);}
vector<Mask> decode(const Key& cols,int rows){
  vector<Mask> f(rows);
  for(size_t x=0;x<cols.size();++x)
    for(int i=0;i<rows;++i) if((cols[x]>>i)&1) f[i]|=Mask(1)<<x;
  return f;
}
Key canon(const vector<Mask>& f,int points){
  int n=f.size();vector<int> deg(points);vector<vector<int>> incident(n);
  for(int i=0;i<n;i++)for(int x=0;x<points;x++)if(f[i]>>x&1){deg[x]++;incident[i].push_back(x);}
  std::map<std::array<int,5>,vector<int>> blocks;
  for(int i=0;i<n;i++){
    std::array<int,5> sig{};for(int j=0;j<3;j++)sig[j]=deg[incident[i][j]];
    std::sort(sig.begin(),sig.begin()+3);
    for(int j=0;j<n;j++){int a=pop(f[i]&f[j]);if(a==0)sig[3]++;if(a==2)sig[4]++;}
    blocks[sig].push_back(i);
  }
  vector<vector<int>> groups;for(auto &[_,b]:blocks)groups.push_back(b);
  vector<int> order(n);
  Key best;
  auto visit=[&](auto&& self,int gr,int pos)->void{
    if(gr<int(groups.size())){
      auto &b=groups[gr];
      do{
        std::copy(b.begin(),b.end(),order.begin()+pos);self(self,gr+1,pos+b.size());
      }while(std::next_permutation(b.begin(),b.end()));
      return;
    }
    Key a(points,0);
    for(int i=0;i<n;i++)for(int x:incident[order[i]])a[x]|=uint16_t(1<<i);
    std::sort(a.begin(),a.end());
    if(best.empty()||a<best)best=a;
  };
  visit(visit,0,0);return best;
}
int main(int argc,char**argv){
  int last=argc>1?std::stoi(argv[1]):7;
  if(last>9||last<2)return 2;
  std::set<Key> level{Key(3,1)};
  for(int n=2;n<=last;n++){
    std::set<Key> next;
    for(const Key& key:level){
      int p=key.size();auto f=decode(key,n-1);
      for(int a=0;a<=p;a++)for(int b=a+1;b<=p+1;b++)for(int c=b+1;c<=p+2;c++){
        if((a>=p)+(b>=p)+(c>=p)!=std::max(0,c+1-p))continue;
        Mask r=(1u<<a)|(1u<<b)|(1u<<c);
        if(std::find(f.begin(),f.end(),r)!=f.end())continue;
        bool ok=true;
        for(int i=0;i<n-1&&ok;i++)for(int j=i+1;j<n-1;j++){
          Mask x=f[i]&f[j];if((f[i]&r)==x&&(f[j]&r)==x){ok=false;break;}
        }
        if(!ok)continue;
        f.push_back(r);next.insert(canon(f,std::max(p,c+1)));f.pop_back();
      }
    }
    level.swap(next);std::cerr<<"rows "<<n<<" types "<<level.size()<<"\n";
    if(n>=6||argc>2){
      std::ofstream out("all_low_"+std::to_string(n)+".txt");
      for(const auto& key:level){for(auto r:decode(key,n))out<<r<<" ";out<<"\n";}
    }
  }
}
