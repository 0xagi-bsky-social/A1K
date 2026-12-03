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
using namespace std;using U=uint64_t;using Vec=vector<int>;
Vec graph(const Vec& k,int y){Vec es;for(int a:k)if(a>>y&1)es.push_back(a^(1<<y));Vec type;
 while(!es.empty()){int seen=es.back(),n=0;for(bool again=true;again;){again=false;for(int t=int(es.size())-1;t>=0;--t)if(seen&es[t]){seen|=es[t];es.erase(es.begin()+t);n++;again=true;}}type.push_back(8*popcount(unsigned(seen))+n);}sort(type.begin(),type.end());return type;}
int main(int argc,char**argv){assert(argc==5);ifstream raw(argv[1],ios::binary),cat(argv[2]);assert(raw&&cat);const string destination=argv[3];int idx=stoi(argv[4]);
 unordered_set<U> feasible;array<uint8_t,16> c;while(raw.read(reinterpret_cast<char*>(c.data()),16)){if(c[0]>19)continue;array<int,4>d{};
  for(int i=0;i<4;i++)for(int m=0;m<16;m++)if(m>>i&1)d[i]+=c[m];if(*min_element(d.begin(),d.end())<9||count(d.begin(),d.end(),15)!=1)continue;
  bool legal=true;for(int i=0;i<4;i++){int h=2*c[0];for(int j=0;j<4;j++)if(j!=i){h+=c[1<<j];int b=(1<<i)|(1<<j),co=0;for(int a=0;a<16;a++)if((a&b)==b)co+=c[a];legal&=d[i]+d[j]>=max(19,16+co);}legal&=h<=60;}if(!legal)continue;
  int p=find(d.begin(),d.end(),15)-d.begin();Vec v;for(int j=0;j<4;j++)if(j!=p)v.push_back(j);
  do{int y=v[0],z=v[1],w=v[2];if(d[y]<12)continue;U key=0;for(int m=0;m<8;m++){int b=1<<p;if(m&1)b|=1<<y;if(m&2)b|=1<<z;if(m&4)b|=1<<w;key|=U(c[b])<<(4*m);}
     for(int m=0;m<4;m++){int b=1<<y;if(m&1)b|=1<<z;if(m&2)b|=1<<w;key|=U(c[b])<<(32+4*m);}feasible.insert(key);
  }while(next_permutation(v.begin(),v.end()));}
 vector<Vec>K,roots;for(string l;getline(cat,l);){istringstream in(l);int d;in>>d;Vec k(d);for(int&r:k)in>>r;if(d==15)roots.push_back(k);K.push_back(k);}
 const auto& k=roots.at(idx);ofstream out(destination);assert(out);int n=0;
 for(int y=0;y<int(bit_width(unsigned(*max_element(k.begin(),k.end()))));y++){Vec g=graph(k,y);vector<U> fields;
  for(int r:k)if(r>>y&1){int e=r^(1<<y),z=countr_zero(unsigned(e)),w=bit_width(unsigned(e))-1;U counts=0;for(int t:k){int f=(t>>y&1)+2*(t>>z&1)+4*(t>>w&1);counts+=U(1)<<(4*f);}fields.push_back(counts);}
  for(int j=0;j<int(K.size());j++){auto& h=K[j];if(h.size()<12||h.size()>14)continue;int span=0;for(int r:h)span=max(span,int(bit_width(unsigned(r))));if(span>=17)continue;
   for(int u=0;u<span;u++)if(graph(h,u)==g){vector<U> ext;
    for(int r:h)if(r>>u&1){int e=r^(1<<u),z=countr_zero(unsigned(e)),w=bit_width(unsigned(e))-1;
     for(int order=0;order<2;order++){U counts=0;for(int t:h)if(!(t>>u&1)){int f=(t>>z&1)+2*(t>>w&1);counts+=U(1)<<(32+4*f);}ext.push_back(counts);swap(z,w);}}
    bool ok=all_of(fields.begin(),fields.end(),[&](U header){return any_of(ext.begin(),ext.end(),[&](U tail){return feasible.count(header|tail);});});
    if(ok){out<<y<<" "<<j<<" "<<u<<"\n";n++;}
   }
  }
 }
 cout<<"root "<<idx<<" singly conditioned partner roles "<<n<<" eligible corner records "<<feasible.size()<<endl;
}
