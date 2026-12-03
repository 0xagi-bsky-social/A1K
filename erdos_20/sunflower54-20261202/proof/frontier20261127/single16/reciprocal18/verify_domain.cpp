// Independently disprove each omitted marked ordinary star by interval propagation and literal triples.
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
using namespace std;
using A=array<int,3>;using D=array<unsigned,17>;
struct Constraint{A site;const vector<A>* words;};
struct Check{
 int degree,mark,span;vector<Constraint> rows;array<int,17> co{};long long visited=0;
 bool search(D dom){
     visited++;bool changed=true;
     while(changed){
         changed=false;int lo=0,hi=0,forced=degree==15;
         for(auto m:dom){if(!m)return false;lo+=countr_zero(m);hi+=bit_width(m)-1;forced+=(m==(1u<<15));}
         if(lo>224-degree||hi<224-degree||forced>7)return false;
         for(auto& c:rows){D out{};for(auto z:*c.words){
             bool good=true;for(int i=0;i<3;i++)if(!(dom[c.site[i]]&(1u<<z[i])))good=false;
             if(good)for(int i=0;i<3;i++)out[c.site[i]]|=1u<<z[i];}
             for(int i:c.site){if(!out[i])return false;changed|=out[i]!=dom[i];dom[i]=out[i];}}
         for(int i=0;i<17;i++){int a=countr_zero(dom[i]),b=bit_width(dom[i])-1;unsigned rem=dom[i],possible=0;
             while(rem){unsigned bit=rem&-rem;rem^=bit;int v=countr_zero(bit);
                 if(lo-a+v<=224-degree&&hi-b+v>=224-degree&&!(forced==7&&v==15&&dom[i]!=bit))possible|=bit;}
             if(!possible)return false;changed|=possible!=dom[i];dom[i]=possible;}
     }
     int next=-1;
     for(int i=0;i<span;i++)if(popcount(dom[i])>=2&&(next<0||make_pair(popcount(dom[i]),-co[i])<make_pair(popcount(dom[next]),-co[next])))next=i;
     if(next<0)return true;
     for(unsigned m=dom[next];m;m&=m-1){D b=dom;b[next]=m&-m;if(search(b))return true;}return false;
 }
};
int main(int argc,char**argv){
 assert(argc==3);ifstream mf(argv[1]),tf(argv[2]);assert(mf&&tf);
 using I=array<int,5>;map<I,vector<A>> rules;int d;A tag,ds;
 while(tf>>d>>tag[0]>>tag[1]>>tag[2]>>ds[0]>>ds[1]>>ds[2]){
     if(d<8||d>15||*min_element(ds.begin(),ds.end())<8)continue;
     int high=find(ds.begin(),ds.end(),16)-ds.begin();rules[{d,tag[0],tag[1],tag[2],high}].push_back(ds);}
 map<int,long long> no,yes,nodes;string line;
 while(getline(mf,line)){
     istringstream r(line);int allowed,m;vector<int>K;int un=0;r>>d>>allowed;while(r>>m){K.push_back(m);un|=m;}assert(int(K.size())==d);
     int n=bit_width(unsigned(un));vector<A> sites,signature;array<int,17>deg{};int N=1<<d;
     for(int f:K){A v,t{};int i=0;for(int x=0;x<n;x++)if((f>>x)&1){v[i++]=x;deg[x]++;}
         // c(f intersect e exactly x) and c(f intersect e exactly the complementary pair).
         for(int j=0;j<3;j++)for(int e:K){int z=e&f;if(z==(1<<v[j]))t[j]++;if(z==(f^(1<<v[j])))t[j]+=4;}
         sites.push_back(v);signature.push_back(t);}
     for(int p=0;p<min(n+1,17);p++){
         if(allowed&(1<<p)){yes[d]++;continue;}
         Check c;c.degree=d;c.mark=p;c.span=n;c.co=deg;
         for(int j=0;j<d;j++){auto v=sites[j],t=signature[j];int h=find(v.begin(),v.end(),p)-v.begin();c.rows.push_back({v,&rules[{d,t[0],t[1],t[2],h}]});}
         sort(c.rows.begin(),c.rows.end(),[](auto& a,auto& b){return a.words->size()<b.words->size();});
         D start{};for(int s=0;s<17;s++)for(int g=8;g<=16;g++){
             if((s==p)!=(g==16))continue;
             int cap=d+g<19?0:min(6,d+g-17);if(deg[s]<=cap)start[s]|=1u<<g;}
         if(c.search(start)){cerr<<"unverified degree "<<d<<" mark "<<p<<" rows";for(int a:K)cerr<<' '<<a;cerr<<endl;return 4;}
         nodes[d]+=c.visited;no[d]++;
     }
 }
 for(int v=8;v<=15;v++)cout<<v<<" independently disproved "<<no[v]<<" retained "<<yes[v]<<" tree nodes "<<nodes[v]<<endl;
}
