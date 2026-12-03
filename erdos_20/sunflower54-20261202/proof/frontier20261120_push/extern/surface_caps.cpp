// Largest possible point degree tested against all high-link models with a
// prescribed family of anchored triples and partial exterior trace types.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Rows=vector<int>;
struct Case{
 int p,n,sites=0;Rows H,ts,anchors;vector<array<int,3>> marks;array<bool,256> known{},permit{};
 void start(){
   for(int h:H)if(h>>p&1){int a=h^(1<<p);anchors.push_back(a);sites|=a;}
   for(int h:anchors){known[h]=true;array<int,3> tr;int i=0;for(int s=h;s;s&=s-1)tr[i++]=countr_zero(unsigned(s));marks.push_back(tr);}
   for(int u:ts)if(u>>p&1)permit[u&sites]=true;
 }
 bool compatible(const Rows& f,const array<int,8>& mp){
   for(int a:f){int q=0;for(int s=sites;s;s&=s-1){int i=countr_zero(unsigned(s));if(a>>mp[i]&1)q|=1<<i;}
      if(!known[q]&&!permit[q])return false;}
   return true;
 }
 bool match(const Rows& f,int j,array<int,8> mp,int used){
   if(j==int(marks.size()))return compatible(f,mp);
   auto key=marks[j];int forced=0;
   for(int i:key)if(mp[i]>=0)forced|=1<<mp[i];
   for(int a:f){if((a&used)!=forced)continue;
      Rows rem;for(int r=a&~forced;r;r&=r-1)rem.push_back(countr_zero(unsigned(r)));
      do{auto next=mp;int k=0;for(int i:key)if(next[i]<0)next[i]=rem[k++];
         if(match(f,j+1,next,used|a))return true;
      }while(next_permutation(rem.begin(),rem.end()));}
   return false;
 }
};
int main(int argc,char**argv){
 vector<vector<Rows>> all(17);
 for(int d=10;d<=16;d++){ifstream f(string(argv[1])+"/eligible_"+to_string(d)+".txt");if(!f)return 2;
   Rows row(d);while(f>>row[0]){for(int j=1;j<d;j++)f>>row[j];
     if(bit_width(unsigned(*max_element(row.begin(),row.end())))<=17)all[d].push_back(row);}}
 int n,k,m;
 while(cin>>n>>k>>m){Rows H(k),ts(m);for(int& h:H)cin>>h;for(int& h:ts)cin>>h;
   for(int p=0;p<n;p++){Case c;c.p=p;c.n=n;c.H=H;c.ts=ts;c.start();int d=16;
     array<int,8> mp;mp.fill(-1);
     for(;d>=10;d--){bool found=false;for(const auto& f:all[d])if(c.match(f,0,mp,0)){found=true;break;}if(found)break;}
     cout<<(p?" ":"")<<d;}
   cout<<endl;
 }
}
