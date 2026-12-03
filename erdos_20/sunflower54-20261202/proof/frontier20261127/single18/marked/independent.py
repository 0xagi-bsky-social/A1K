"""Independent phi checks from a second complete catalogue and a second marked-graph labeling algorithm."""
from templates import H,TOP,sides,side_options,role
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess,sys
def run(types):
    old=TOP.parent.parent/'frontier20261120_push/boards56';s=(TOP/'alternate_covered.cpp').read_text()
    def once(a,b):
        nonlocal s
        assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b)
    once('for(int i=1;i<argc;i++)requested.push_back(stoul(argv[i]));','M select=stoul(argv[1]);bool required=popcount(select)==3;for(int i=2;i<argc;i++)requested.push_back(stoul(argv[i]));')
    once('count++;\n  for(int p:points(U))','count++;if(d>14)continue;\n  for(int p:points(U))')
    once('   if(shared.size()!=requested.size()||popcount(near)!=a)continue;','''   if(shared.size()!=requested.size()||popcount(near)!=a)continue;
   if(unrooted.size()>=9){
      vector<M> neighbors(unrooted.size());for(int u=0;u<(int)unrooted.size();u++)for(int v=0;v<u;v++)if(unrooted[v]&unrooted[u]){neighbors[u]|=1u<<v;neighbors[v]|=1u<<u;}
      auto check=[&](auto&&self,M rem,int got)->bool{if(got>=9)return true;if(popcount(rem)+got<9)return false;int i=countr_zero(rem);rem&=rem-1;return self(self,rem&neighbors[i],got+1)||self(self,rem,got);};
      if(check(check,(1u<<unrooted.size())-1,0))continue;
   }''')
    once('if(all_of(unrooted.begin(),unrooted.end(),[&](M t){return (t&marked)!=0;})){','{')
    once('for(auto&im:images){auto encoded=overlap;for(int j=0;j<(int)im.size();j++)encoded[j]+=im[j];sort(encoded.begin(),encoded.end());all.insert(encoded);}','''for(auto&im:images){
       bool ok=!required;
       if(required){for(int j=0;j<(int)im.size();j++)if(im[j]==select&&popcount(unrooted[j]&near)==3)ok=true;}
       else{for(int j=0;j<(int)im.size();j++)if(!(im[j]&select)&&overlap[j]==0){ok=false;break;}}
       if(!ok)continue;
       auto encoded=overlap;for(int j=0;j<(int)im.size();j++)encoded[j]+=im[j];sort(encoded.begin(),encoded.end());all.insert(encoded);
      }''')
    src=H/'alternate_marked_cover.cpp';src.write_text(s)
    with TemporaryDirectory() as td:
        t=Path(td);exe=t/'alt';subprocess.run(['g++','-O3','-std=c++20',src,'-o',exe],check=True)
        cat=t/'catalogue';code=f"import sys;sys.path.insert(0,{str(old)!r});import replay_no20;print(''.join(l+'\\n' for l in replay_no20.independent_input().splitlines() if int(l.split()[0])<=14),end='')"
        with cat.open('w') as out:subprocess.run([sys.executable,'-c',code],stdout=out,check=True)
        seen=set()
        for idx in types:
            for link in sides(idx):
                for own in side_options(link):
                    for q in range(6):
                        key,e,k,_=role(link,own,q)
                        if key in seen:continue
                        seen.add(key);dest=H/(key+'.txt');copy=t/'patterns'
                        with cat.open() as inp,copy.open('w') as out:z=subprocess.run([exe,str(k),*map(str,e)],stdin=inp,stdout=out,stderr=subprocess.PIPE,text=True,check=True)
                        assert copy.read_bytes()==dest.read_bytes()
                        print('verified',idx,key,z.stderr.strip(),flush=True)
if __name__=='__main__':run(list(map(int,sys.argv[1:])))
