// Project a complete point-link model onto a named board with fixed four-sets.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using Rows=vector<int>;
struct Job{
 int p,n,s;Rows fixed,types,anchors,cols;vector<array<int,3>> marks;
 set<Rows> patterns;
 void setup(){
    for(int h:fixed)if((h>>p)&1){
      int a=h^(1<<p);anchors.push_back(a);array<int,3> t;int i=0;
      for(int b=a;b;b&=b-1)t[i++]=countr_zero(unsigned(b));marks.push_back(t);
    }
    int seen=0;for(int a:anchors)seen|=a;
    if(popcount(unsigned(seen))!=n-1){cerr<<"incomplete anchoring"<<endl;exit(3);}
    for(int j=0;j<int(types.size());j++)if(types[j]>>p&1)cols.push_back(j);
 }
 void accept(const Rows& f,const array<int,8>& map){
    Rows counts(types.size());vector<bool> used(fixed.size());
    for(int a:f){
      int t=1<<p;
      for(int j=0;j<n;j++)if(j!=p && (a>>map[j]&1))t|=1<<j;
      auto known=find(fixed.begin(),fixed.end(),t);
      if(known!=fixed.end()){
        if(used[known-fixed.begin()])return;
        used[known-fixed.begin()]=true;continue;
      }
      auto it=lower_bound(types.begin(),types.end(),t);if(it==types.end()||*it!=t)return;counts[it-types.begin()]++;
    }
    Rows v;for(int i:cols)v.push_back(counts[i]);patterns.insert(v);
 }
 void map_family(const Rows& f,int row,array<int,8> mp,int used){
    if(row==int(marks.size())){accept(f,mp);return;}
    auto key=marks[row];
    int forced=0;for(int j:key)if(mp[j]>=0)forced|=1<<mp[j];
    for(int a:f){
       if((a&used)!=forced)continue;
       Rows rem;for(int r=a&~forced;r;r&=r-1)rem.push_back(countr_zero(unsigned(r)));
       do{
          auto next=mp;int k=0;for(int j:key)if(next[j]<0)next[j]=rem[k++];
          map_family(f,row+1,next,used|a);
       }while(next_permutation(rem.begin(),rem.end()));
    }
 }
};
int main(int argc,char**argv){
 int n,h,m;cin>>n>>h>>m;Rows H(h),types(m);for(int& a:H)cin>>a;for(int& a:types)cin>>a;vector<Job> jobs;
 for(int p=0;p<n;p++){Job j;j.p=p;j.n=n;j.fixed=H;j.types=types;j.setup();jobs.push_back(j);}
 long long total=0;
 for(int z=1;z<argc;z++){
    ifstream input(argv[z]);if(!input)return 2;int degree=0;
    string file(argv[z]);auto lo=file.find_last_of('_'),hi=file.find_last_of('.');degree=stoi(file.substr(lo+1,hi-lo-1));
    Rows f(degree);while(input>>f[0]){for(int i=1;i<degree;i++)input>>f[i];++total;
        if(bit_width(unsigned(*max_element(f.begin(),f.end())))>17)continue;
        for(auto& job:jobs){array<int,8> mp;mp.fill(-1);job.map_family(f,0,mp,0);}
    }
 }
 for(auto& job:jobs){cout<<job.cols.size()<<" "<<job.patterns.size();for(int i:job.cols)cout<<" "<<i;cout<<"\n";
    for(const auto& row:job.patterns){for(int u:row)cout<<u<<" ";cout<<"\n";}
    cerr<<job.p<<" "<<job.patterns.size()<<"\n";
 }
 cerr<<"input models "<<total<<endl;
}
