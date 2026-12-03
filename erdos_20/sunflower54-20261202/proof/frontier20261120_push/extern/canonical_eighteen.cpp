// Canonical form invariant under every site permutation. Color refinement only
// splits invariant cells; remaining permutations in each cell are all tested.
#include <algorithm>
#include <array>
#include <bit>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Rows=array<int,18>;
using Sig=vector<int>;
Rows canonical(const Rows& f){
  vector<int> col(10);for(int x:f)for(int i=0;i<10;i++)col[i]+=(x>>i)&1;
  for(int round=0;round<10;round++){
   array<Sig,18> rc;for(int j=0;j<18;j++){for(int i=0;i<10;i++)if(f[j]>>i&1)rc[j].push_back(col[i]);sort(rc[j].begin(),rc[j].end());}
   map<Sig,int> row_names;for(auto& v:rc)row_names[v]=0;int id=0;for(auto& a:row_names)a.second=id++;
   array<Sig,10> pc;for(int i=0;i<10;i++){
     pc[i].push_back(col[i]);
     for(int j=0;j<18;j++)if(f[j]>>i&1)pc[i].push_back(row_names[rc[j]]);
     sort(pc[i].begin()+1,pc[i].end());
   }
   map<Sig,int> colors;for(auto& a:pc)colors[a]=0;id=0;for(auto& a:colors)a.second=id++;
   vector<int> next(10);for(int i=0;i<10;i++)next[i]=colors[pc[i]];
   if(col==next)break;
   col=next;
  }
  map<int,vector<int>> parts;for(int i=0;i<10;i++)parts[col[i]].push_back(i);
  vector<vector<int>> groups;for(auto& p:parts)groups.push_back(p.second);
  Rows best;best.fill(1024);int image[10]{};
  function<void(int,int)> choose=[&](int b,int pos){
    if(b==(int)groups.size()){
      Rows mapped;for(int j=0;j<18;j++){int x=f[j],y=0;for(;x;x&=x-1)y|=image[countr_zero(unsigned(x))];mapped[j]=y;}
      sort(mapped.begin(),mapped.end());if(mapped<best)best=mapped;return;
    }
    auto& v=groups[b];do{int k=pos;for(int i:v)image[i]=1<<k++;
      choose(b+1,k);
    }while(next_permutation(v.begin(),v.end()));
  };choose(0,0);return best;
}
int main(){string kind;Rows f;map<Rows,int> sets;set<pair<Rows,string>> seen;
 while(cin>>kind){for(int& r:f)if(!(cin>>r))return 2;sort(f.begin(),f.end());
   if(seen.emplace(f,kind).second)sets[canonical(f)]|=(kind=="both"?3:kind=="ten"?2:1);
 }
 for(auto& [r,k]:sets){cout<<(k==3?"both":k==2?"ten":"zero");for(int x:r)cout<<" "<<x;cout<<'\n';}
}
