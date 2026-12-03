"""Use a separate component-by-edge-merging graph reconstruction on the independent physical star program."""
from pathlib import Path
p=Path(__file__).resolve().parent;src=(p/'nines_stars_replay.cpp').read_text();a='  U boardEnd=1u<<n,L=0;'
insert="""  vector<int> ids(n);
  for(int a=0;a<n;++a){
   vector<pair<U,int>> parts;
   for(U e0:e)if((e0>>a)&1){
    U edge=e0^(1u<<a);int total=1;vector<pair<U,int>> next;
    for(auto [z,c]:parts){if(z&edge){edge|=z;total+=c;}else next.emplace_back(z,c);}
    next.emplace_back(edge,total);parts=move(next);
   }
   vector<int> vals;for(auto [v,m]:parts)vals.push_back(2*popcount(v)+(m==popcount(v)));
   sort(vals.begin(),vals.end());ids[a]=vals[0]+(vals.size()==2?32*vals[1]:0);
  }
"""
assert src.count(a)==1;src=src.replace(a,insert+a)
a='sort(key.begin()+1,key.end());table[key]=max(W,table[key]);'
b='sort(key.begin()+1,key.end());vector<int> gg;for(int a=0;a<n;++a)if(d==9||(L>>a&1))gg.push_back(ids[a]);sort(gg.begin(),gg.end());key.insert(key.end(),gg.begin(),gg.end());table[key]=max(W,table[key]);'
assert src.count(a)==1;(p/'nines_graph_replay.cpp').write_text(src.replace(a,b))
