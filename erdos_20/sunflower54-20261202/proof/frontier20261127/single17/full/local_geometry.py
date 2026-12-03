"""Filter actual complete site links with the all-support three-singleton bound 62."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import subprocess,sys
H=Path(__file__).resolve().parent;TOP=H.parents[1]/'single18'

def admissible(F,p,N,limit=62):
    d=len(F)
    return all(sum((r&t).bit_count() for t in F if t!=r)+2*N+3-limit <= 2*d+42+3*int(p>=0 and bool(r>>p&1)) for r in F)
def census(N):
    tally=Counter()
    for line in (TOP/'complete_through15.txt').read_text().splitlines():
        d,*F=map(int,line.split())
        if not 1<=d<=14:continue
        tally[d,'all']+=1
        if admissible(F,-1,N):tally[d,'outside']+=1
        if any(admissible(F,p,N) for p in range(max(F).bit_length()) if any(r>>p&1 for r in F)):tally[d,'inside']+=1
    for d in range(1,15):print('degree',d,'all',tally[d,'all'],'near admitted',tally[d,'inside'],'external admitted',tally[d,'outside'])
    assert min(d for d in range(1,15) if tally[d,'outside'])>=N-49

def build(N):
    complete='--global8' in sys.argv
    eight='--pure8' in sys.argv or complete
    for mode in ('ordinary','flags','marked'):
        path=TOP/('general_'+mode+'.cpp') if mode!='marked' else TOP/'marked_general/general_marked.cpp'
        src=path.read_text()
        family='F' if mode!='marked' else 'family'
        text='for(int p:sites(all)){ ' if mode!='marked' else 'for(int p:bits(all)){'
        origin=text.rstrip()
        src=src.replace(origin, '''
        vector<int> weights;
        for(U row:FAMILY){int t=0;for(U another:FAMILY)if(row!=another)t+=popcount(row&another);weights.push_back(t);}
        LOOP
            bool permitted=true;
            for(int i=0;i<d;++i)if(weights[i]+CONSTANT>2*d+42+3*int((FAMILY[i]>>p)&1)){permitted=false;break;}
            if(!permitted)continue;
        '''.replace('FAMILY',family).replace('LOOP',origin).replace('CONSTANT',str(2*N-57 if '--c60' in sys.argv else 2*N-58 if '--c61' in sys.argv else 2*N-59)))
        if eight:
            site='''            if(!permitted)continue;'''
            check='''            U candidates=0;
            for(int i=0;i<d;i++)if((FAMILY[i]&(1u<<p))==0)candidates|=1u<<i;
            if(popcount(candidates)>=8){
                vector<U> adj(d,0);
                for(int i=0;i<d;i++)for(int j=0;j<d;j++)if(i!=j&&(FAMILY[i]&FAMILY[j]))adj[i]|=1u<<j;
                auto cli=[&](auto&& self,U available,int need)->bool{
                    if(!need)return true;
                    while(popcount(available)>=need){int i=countr_zero(available);available&=available-1;if(self(self,available&adj[i],need-1))return true;}
                    return false;
                };
                if(cli(cli,candidates,8))continue;
            }'''
            if complete:check=check.replace('if((FAMILY[i]&(1u<<p))==0)','')
            src=src.replace(site,site+'\n'+check.replace('FAMILY',family))
        assert 'bool permitted=true' in src
        suffix='_global8' if complete else '_pure8' if eight else '';suffix+=('_h60' if '--c60' in sys.argv else '_h61' if '--c61' in sys.argv else '');op=H/f'local_{mode}_{N}{suffix}.cpp';op.write_text(src);subprocess.run(['g++','-std=c++20','-O3',op,'-o',f'/tmp/sf17_local_{mode}_{N}{suffix}'],check=True)
if __name__=='__main__':(build if sys.argv[1]=='build' else census)(int(sys.argv[2]))
