"""Retain the entire graph at every cross pair between a degree-nine site and an ordinary site."""
from pathlib import Path
p=Path(__file__).resolve().parent;source=(p/'separated_nines.cpp').read_text()
a='  auto accept=[&](U L,U rows){'
code="""  vector<int> graphs(n,0);
  for(int s=0;s<n;++s){
   array<U,17> adj{};U used=0;for(U x:E)if(x>>s&1){U e=x^(1u<<s);used|=e;int a=countr_zero(e),b=bit_width(e)-1;adj[a]|=1u<<b;adj[b]|=1u<<a;}
   vector<int> cc;
   while(used){U old=0,part=used&-used;while(old!=part){old=part;for(U z=old;z;z&=z-1)part|=adj[countr_zero(z)];}
    bool cycle=true;for(U z=part;z;z&=z-1)cycle&=popcount(adj[countr_zero(z)])==2;
    cc.push_back(2*popcount(part)+cycle);used&=~part;
   }
   sort(cc.begin(),cc.end());if(cc.size()>2)throw 1;graphs[s]=cc[0]+(cc.size()==2?32*cc[1]:0);
  }
"""
assert source.count(a)==1;source=source.replace(a,code+a)
a='sort(key.begin()+1,key.end());bank[key]=max(W,bank[key]);'
b="""sort(key.begin()+1,key.end());vector<int> colors;for(int s=0;s<n;++s)if(d==9||((L>>s)&1))colors.push_back(graphs[s]);
   sort(colors.begin(),colors.end());key.insert(key.end(),colors.begin(),colors.end());bank[key]=max(W,bank[key]);"""
assert source.count(a)==1;(p/'nines_graph.cpp').write_text(source.replace(a,b))
