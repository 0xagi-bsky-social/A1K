// Match all through-q residual pair graphs and read off the exterior hub trace.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;using U=unsigned;using Key=uint64_t;
vector<int> indices(U x){vector<int>v;for(;x;x&=x-1)v.push_back(countr_zero(x));return v;}
Key encode(const array<int,8>&a){Key v=0;for(int c:a)v=v*17+c;return v;}
vector<U> reduced(vector<U>g,const vector<int>&labels){vector<U>r;for(auto x:g){U y=0;for(unsigned i=0;i<labels.size();i++)if(x>>labels[i]&1)y|=1u<<i;r.push_back(y);}sort(r.begin(),r.end());return r;}
int main(int argc,char**argv){if(argc!=2)return 2;string src=argv[1];int c,h,d;U K;int count;
 while(cin>>c>>K>>h>>d>>count){vector<U> star(15);for(U&x:star)cin>>x;map<Key,int>counts;
  for(int j=0;j<count;j++){array<int,8>a;for(int&x:a)cin>>x;counts[encode(a)]=0;}
  vector<U> own;U support=0;for(U r:star)if(r>>h&1){own.push_back(r^(1u<<h));support|=own.back();}
  auto known=indices(support),klabels=indices(K^(1u<<h));auto tar=reduced(own,known);
  if(klabels.size()!=3)return 3;
  ifstream file(src+"/eligible_"+to_string(d)+".txt");if(!file)return 5;
  vector<U> f(d);map<vector<U>,vector<vector<int>>> allowed;int model=0;
  while(file>>f[0]){for(int j=1;j<d;j++)file>>f[j];U all=0;for(U x:f)all|=x;if(bit_width(all)>17){model++;continue;}
   for(int p:indices(all)){vector<U> g;U paired=0;for(U r:f)if(r>>p&1){g.push_back(r^(1u<<p));paired|=g.back();}
    if(g.size()!=own.size()||popcount(paired)!=int(known.size()))continue;auto local=indices(paired);auto G=reduced(g,local);
    if(!allowed.count(G)){auto &opts=allowed[G];vector<int>perm(known.size());for(unsigned j=0;j<perm.size();j++)perm[j]=j;
     do{vector<U> im;for(U x:G){U v=0;for(int j:indices(x))v|=1u<<perm[j];im.push_back(v);}sort(im.begin(),im.end());if(im==tar)opts.push_back(perm);
     }while(next_permutation(perm.begin(),perm.end()));
    }
    for(auto& perm:allowed[G]){array<int,3> place;
     for(int j=0;j<3;j++)for(unsigned i=0;i<perm.size();i++)if(known[perm[i]]==klabels[j])place[j]=local[i];
     array<int,8>a{};for(U r:f)if(!(r>>p&1)){
      int code=((r>>place[0])&1)|(((r>>place[1])&1)<<1)|(((r>>place[2])&1)<<2);++a[code];}
     Key key=encode(a);auto it=counts.find(key);if(it!=counts.end()){
      ++(it->second);
      cout<<"M "<<key<<" "<<model<<" "<<p;for(unsigned i=0;i<local.size();i++)cout<<" "<<local[i]<<" "<<known[perm[i]];cout<<"\n";
     }
    }
   }model++;
  }
  cout<<"T "<<c<<" "<<h<<" "<<d<<" "<<counts.size()<<" "<<model<<"\n";cout.flush();
 }
}
