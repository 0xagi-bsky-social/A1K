// Enumerate actual ambient grades around each full star, and match pair graphs with graded vertices.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using M=unsigned;
using I=uint64_t;
using V=vector<int>;
using W=vector<I>;
int main(int argc,char**argv){
 if(argc<7)return 2;int board=stoi(argv[4]);V freq(15);for(int i=5;i<argc;i++)freq.at(stoi(argv[i]))++;
 if(argc-5!=board)return 3;
 const array<int,15> upper{0,0,0,0,0,0,0,0,288,359,442,533,636,741,858};int surplus=-11952;
 for(int d=9;d<=14;d++)surplus+=freq[d]*upper[d];
 ifstream in(argv[1]),rows(argv[2]);ofstream output(argv[3]);if(!in||!rows||!output)return 5;
 set<I> rowTokens;I token;while(rows>>token)rowTokens.insert(token);
 vector<int> counts(15);map<W,int> bank;string line;
 while(getline(in,line)){
  istringstream s(line);int d;s>>d;if(d<9||d>14||!freq[d])continue;
  vector<M>E;M e,Vset=0;while(s>>e){E.push_back(e);Vset|=e;}int n=bit_width(Vset);if(n>=board)continue;
  V B,U,C,slot(n),grades(n);vector<V> rowsite;
  int weight=0;
  for(int i=0;i<d;i++){M y=E[i];int b=0,c=-3,u=0;for(M z:E){int k=popcount(z&y);b+=array<int,4>{6,3,2,3}[k];c+=k;u+=!k;}
   C.push_back(c);B.push_back(b);U.push_back(u);weight+=b;V a;for(M z=y;z;z&=z-1){int k=countr_zero(z);a.push_back(k);slot[k]|=1<<i;}rowsite.push_back(a);}
  if(weight<upper[d]-surplus)continue;
  vector<vector<pair<bool,V>>> graphs(n);
  for(int j=0;j<n;j++){
   vector<V> adj(n);M active=0;
   for(M z:E)if(z>>j&1){M y=z^(1u<<j);int x=countr_zero(y),a=bit_width(y)-1;adj[x].push_back(a);adj[a].push_back(x);active|=y;}
   while(active){M part=active&-active,old=0;while(old!=part){old=part;for(M z=old;z;z&=z-1)for(int x:adj[countr_zero(z)])part|=1u<<x;}
    active&=~part;int start=countr_zero(part);bool cy=true;for(M z=part;z;z&=z-1)if(adj[countr_zero(z)].size()==1){start=countr_zero(z);cy=false;break;}
    V walk;int prev=-1,cur=start;while(true){walk.push_back(cur);int next=-1;for(int x:adj[cur])if(x!=prev){next=x;break;}if(next<0||next==start)break;prev=cur;cur=next;}
    graphs[j].push_back({cy,walk});}}
  V order(n),available=freq;available[d]--;for(int j=0;j<n;j++)order[j]=j;
  sort(order.begin(),order.end(),[&](int x,int y){return popcount((M)slot[x])>popcount((M)slot[y]);});
  auto emit=[&](){
   W key{(I)d};for(int i=0;i<d;i++){array<int,4>a{d,0,0,0};for(int k=0;k<3;k++)a[k+1]=grades[rowsite[i][k]];
    sort(a.begin(),a.end());int word=0;for(int k=0;k<4;k++)word|=a[k]<<(4*k);I t=(I((d*100+B[i])*16+U[i])<<16)|word;if(!rowTokens.contains(t))return;key.push_back(t);}
   sort(key.begin()+1,key.end());for(int j=0;j<n;j++){int dj=grades[j];if(dj==d)continue;
    vector<I> parts;for(auto&[cy,a]:graphs[j]){int sz=a.size();I best=~I(0);for(int off=0;off<(cy?sz:1);off++)for(int rev:{0,1}){I word=0;
      for(int t=0;t<sz;t++){int ix=rev?sz-1-t:t;word=(word<<3)|(grades[a[(off+ix)%sz]]-8);}best=min(best,word);}
     if(sz>6)throw 77;parts.push_back((best<<4)|(sz*2+cy));}
    sort(parts.begin(),parts.end());if(parts.size()>2)throw 78;I pair=(I(min(d,dj)*16+max(d,dj))<<46)|(parts.front()<<23)|(parts.size()>1?parts.back():0);
    key.push_back(2*pair+(d<dj));}
   sort(key.begin()+1+d,key.end());bank[key]=weight;counts[d]++;};
  auto visit=[&](auto&&self,int pos)->void{
   if(pos==n){emit();return;}int j=order[pos],c=popcount((M)slot[j]);int bound=array<int,7>{0,19,19,20,20,21,22}.at(c);
   for(int g=9;g<=14;g++)if(available[g]&&d+g>=bound){grades[j]=g;available[g]--;bool ok=true;
    for(int i=0;i<d&&ok;i++)if(slot[j]>>i&1){int sum=2*d-53-C[i];bool complete=true;for(int t:rowsite[i]){sum+=grades[t]?grades[t]:14;complete&=grades[t]>0;}if(sum<0)ok=false;
      if(complete&&ok){auto a=array<int,4>{d,grades[rowsite[i][0]],grades[rowsite[i][1]],grades[rowsite[i][2]]};sort(a.begin(),a.end());I w=0;for(int k=0;k<4;k++)w|=I(a[k])<<(4*k);ok=rowTokens.contains((I((d*100+B[i])*16+U[i])<<16)|w);}}
    if(ok)self(self,pos+1);available[g]++;grades[j]=0;}
  };visit(visit,0);
 }
 for(const auto&[z,w]:bank){output<<z[0]<<' '<<w;for(int i=1;i<z.size();i++)output<<' '<<z[i];output<<'\n';}
 for(int i=9;i<=14;i++)cout<<i<<' '<<counts[i]<<'\n';cout<<"distinct "<<bank.size()<<'\n';
}
