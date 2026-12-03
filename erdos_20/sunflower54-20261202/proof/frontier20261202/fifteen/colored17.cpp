#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using Four=array<int,4>;using Vec=vector<int>;using Raw=array<unsigned char,16>;
int main(int argc,char**argv){assert(argc==7);int h=stoi(argv[1]);constexpr int v=17;ifstream tokens(argv[2]),links(argv[3]),raw(argv[4],ios::binary),covered(argv[5]);ofstream out(argv[6],ios::binary);assert(tokens&&links&&raw&&covered&&out);
 map<Four,int> ids;Four tt;while(tokens>>tt[0]>>tt[1]>>tt[2]>>tt[3])ids[tt]=ids.size();const int pad=10*ids.size();set<int>closed;int i;while(covered>>i)closed.insert(i);
 map<vector<int>,int>gids;auto graph=[&](const Vec& k,int j){Vec es,features;for(int r:k)if(r>>j&1)es.push_back(r^(1<<j));
  while(!es.empty()){int used=es.back(),n=0;for(bool again=true;again;){again=false;for(int i=int(es.size())-1;i>=0;i--)if(used&es[i]){used|=es[i];es.erase(es.begin()+i);n++;again=true;}}features.push_back(8*popcount(unsigned(used))+n);}
  sort(features.begin(),features.end());auto [it,b]=gids.emplace(features,int(gids.size()));return it->second;};
 using Star=array<int,34>;using Row=array<int,6>;set<Row>rr;set<Star>ss;int peakIndex=0;
 // Fields are external graph codes (padded with -1), grade, weight, and fifteen typed row incidences.
 for(string l;getline(links,l);){istringstream is(l);int d;is>>d;if(d<9||d>15)continue;Vec k(d),tok(d);array<int,16>inc{},gg{};array<array<int,16>,15>tags{};int mask=0,w=0,ix=-1;if(d==15)ix=peakIndex++;
  for(int&r:k){is>>r;mask|=r;}int span=bit_width(unsigned(mask));if(span>=v||d==15&&(span>v-h||h==1&&closed.count(ix)))continue;
  for(int j=0;j<v-1;j++)gg[j]=graph(k,j);
  for(int a=0;a<d;a++){int r=k[a],z=0,b=0;Four t{d,0,0,0};int n=1;for(int f:k){int l=popcount(unsigned(r&f));z+=l==0;b+=l==2;}
   w+=3*(d+z)-b;for(int bits=r;bits;bits&=bits-1){int e=bits&-bits,j=countr_zero(unsigned(e));inc[j]|=1<<a;int mark=0;for(int f:k)if(f!=r)mark+=int((r&f)==e)+4*int((r&f)==(r^e));tags[a][j]=t[n++]=mark;}
   sort(t.begin()+1,t.end());tok[a]=ids.at(t);}
  auto save=[&](int marks,int occ){Star a;a.fill(-1);a[0]=d;a[1]=w;for(int r=0;r<15;r++)a[r+2]=pad;
   for(int r=0;r<d;r++){int tag=0;if(d==15)tag=9;else{int z=marks&k[r];if(z)tag=1+tags[r][countr_zero(unsigned(z))];}a[2+r]=10*tok[r]+tag;}sort(a.begin()+2,a.begin()+17);
   int n=17;if(d==15){for(int j=0;j<v-h;j++)a[n++]=gg[j];}else for(int b=marks;b;b&=b-1)a[n++]=gg[countr_zero(unsigned(b))];sort(a.begin()+17,a.begin()+n);ss.insert(a);};
  if(d==15){save(0,0);continue;}
  auto pick=[&](auto&& go,int start,int left,int marks,int unionRows)->void{
   if(!left){if(d-popcount(unsigned(unionRows))<=55-15*h)save(marks,unionRows);return;}
   bool unused=false;for(int j=start;j+left<=v-1;j++){if(inc[j]&unionRows)continue;if(!inc[j]&&unused)continue;if(!inc[j])unused=true;go(go,j+1,left-1,marks|(1<<j),unionRows|inc[j]);}};pick(pick,0,h,0,0);
 }
 Raw c;while(raw.read(reinterpret_cast<char*>(c.data()),16)){Four D{};for(int i=0;i<4;i++)for(int j=0;j<16;j++)if(j>>i&1)D[i]+=c[j];
  if(c[0]>19||*min_element(D.begin(),D.end())<9||count(D.begin(),D.end(),15)>1)continue;int peak=find(D.begin(),D.end(),15)-D.begin();Row r{19-c[0],int(peak<4),0,0,0,0};bool keep=true;
  for(int i=0;i<4;i++){Four t{D[i],0,0,0};int n=1,g=2*c[0],tag=peak==4?0:peak==i?9:1+c[(1<<i)|(1<<peak)]+4*c[15^(1<<peak)];
   for(int j=0;j<4;j++)if(i!=j){int b=(1<<i)|(1<<j),co=0;for(int z=0;z<16;z++)if((z&b)==b)co+=c[z];keep&=D[i]+D[j]>=max(19,16+co);g+=c[1<<j];t[n++]=c[b]+4*c[15^(1<<j)];}
   keep&=g<=60;sort(t.begin()+1,t.end());r[2+i]=10*ids.at(t)+tag;}if(keep){sort(r.begin()+2,r.end());rr.insert(r);}}
 array<int,4> head{pad,int(gids.size()),int(ss.size()),int(rr.size())};out.write(reinterpret_cast<char*>(head.data()),sizeof(head));for(auto& r:ss)out.write(reinterpret_cast<const char*>(r.data()),sizeof(r));for(auto& r:rr)out.write(reinterpret_cast<const char*>(r.data()),sizeof(r));cout<<"h "<<h<<" stars "<<ss.size()<<" rows "<<rr.size()<<" graphs "<<gids.size()<<endl;
}
