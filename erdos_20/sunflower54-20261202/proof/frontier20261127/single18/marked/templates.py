"""Local certificates at a point with a marked four-set on its six-site side and an opposite four-set."""
from pathlib import Path
from itertools import combinations
from tempfile import TemporaryDirectory
import subprocess,sys
H=Path(__file__).resolve().parent;TOP=H.parent;sys.path.insert(0,str(TOP))
from external_nine import expand,vertices,bit
from domains import autos
from supports import shape
def sides(type):
    L='9' if type==0 else '10';M='9' if type==0 else '8a'
    return tuple(sorted(bit(z) for z in shape[L])),tuple(sorted(bit(z) for z in shape[M]))
def side_options(f):
    G=autos(f);all4={bit(z) for z in combinations(range(6),4)};m=[]
    while all4:
        h=min(all4);all4-={expand(h,g) for g in G};m.append(h)
    return m
def role(f,own,q):
    graph=[r^(1<<q) for r in f if r>>q&1];v=vertices(graph);assert len(v)==5
    edges=tuple(sorted(bit(j for j,u in enumerate(v) if e>>u&1) for e in graph))
    pick=bit(j for j,u in enumerate(v) if own>>u&1)
    key='_'.join(map(str,edges))+f'__{pick}';return key,edges,pick,v
def main():
    exe='/tmp/sf18_marked_physical';src=(TOP/'covered_links.cpp').read_text()
    def once(a,b):
        nonlocal src
        assert src.count(a)==1,(a,src.count(a));src=src.replace(a,b)
    once('for(int i=1;i<argc;i++)model.push_back(stoul(argv[i]));','U chosen=stoul(argv[1]);bool required=popcount(chosen)==3;for(int i=2;i<argc;i++)model.push_back(stoul(argv[i]));')
    once('U all=0;for(U&r:family){cin>>r;all|=r;}','U all=0;for(U&r:family){cin>>r;all|=r;}if(d>14)continue;')
    once('   if(any_of(other.begin(),other.end(),[&](U r){return (r&~names)==0;}))continue;', '''   if(other.size()>=9){
      vector<U> ng(other.size());for(int i=0;i<(int)other.size();i++)for(int j=0;j<(int)other.size();j++)if(i!=j&&(other[i]&other[j]))ng[i]|=1u<<j;
      auto clique=[&](auto&&self,U cand,int need)->bool{if(!need)return true;while(popcount(cand)>=need){int i=countr_zero(cand);cand&=cand-1;if(self(self,cand&ng[i],need-1))return true;}return false;};
      if(clique(clique,(1u<<other.size())-1,9))continue;
   }''')
    old='''   for(U h=free;;h=(h-1)&free){if(popcount(h)<=4&&all_of(other.begin(),other.end(),[&](U x){return x&h;})){
     placements++;for(auto&v:mp){vector<int> codes;for(U x:other){U z=0;for(int i=0;i<n;i++)if(x>>original[i]&1)z|=1u<<v[i];codes.push_back((popcount(x&h)<<6)+z);}sort(codes.begin(),codes.end());patterns.insert(codes);}
    }if(!h)break;}'''
    new='''   for(auto&v:mp){
       U selected=0;for(int i=0;i<n;i++)if(chosen>>v[i]&1)selected|=1u<<original[i];
       if(required&&find(other.begin(),other.end(),selected)==other.end())continue;
       vector<U> nearParts;for(U x:other){U z=0;for(int i=0;i<n;i++)if(x>>original[i]&1)z|=1u<<v[i];nearParts.push_back(z);}
       for(U h=free;;h=(h-1)&free){
           if(popcount(h)<=4&&(required||all_of(other.begin(),other.end(),[&](U t){return t&(h|selected);}))){
               vector<int> codes;for(int j=0;j<(int)other.size();j++)codes.push_back(nearParts[j]+64*popcount(other[j]&h));sort(codes.begin(),codes.end());patterns.insert(codes);placements++;
           }
           if(!h)break;
       }
   }'''
    once(old,new);(H/'marked_cover.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++20',str(H/'marked_cover.cpp'),'-o',exe],check=True)
    done=set()
    for idx in (0,1):
        for f in sides(idx):
            for own in side_options(f):
                for q in range(6):
                    key,edges,pick,_=role(f,own,q)
                    if key in done:continue
                    done.add(key);dest=H/(key+'.txt')
                    with (TOP/'complete_through15.txt').open() as inp,dest.open('w') as out:z=subprocess.run([exe,str(pick),*map(str,edges)],stdin=inp,stdout=out,stderr=subprocess.PIPE,text=True,check=True)
                    print(idx,own,q,key,z.stderr.strip(),flush=True)
if __name__=='__main__':main()
