"""Construct compact fixed-size bitset engines and add the disjoint-neighbor feasibility test."""
from pathlib import Path
import subprocess,sys
d=Path(__file__).resolve().parent;old=d.parents[1]/'frontier20261120_push/next'
s=(old/'pair_tail.hpp').read_text()
start='    bool search(Bits available,int required){'
test='''    std::vector<Bits> hits;
    std::vector<int> mandatoryIds;
    std::vector<int> graphDeficit;
    bool tighten(Bits& poolBits,int wanted) const {
        for(auto h:mandatoryIds){
            int d=graphDeficit[h];
            if(d>20)return false;
            if(d==20)poolBits&=hits[h];
            else if(wanted>20-d && int((poolBits&hits[h]).count())<wanted-(20-d))return false;
        }
        return int(poolBits.count())>=wanted;
    }
    bool search(Bits available,int required){'''
assert s.count(start)==1;s=s.replace(start,test)
s=s.replace('        if(!required)return true;','        if(!tighten(available,required))return false;\n        if(!required)return true;')
s=s.replace('            fixed.push_back(r);','''            int id=initialCount+i;
            mandatoryIds.push_back(id);
            for(auto h:mandatoryIds)if(h!=id && !hits[h].test(i))++graphDeficit[h];
            graphDeficit[id]=0;for(int j=0;j<int(fixed.size());j++)graphDeficit[id]+=!(fixed[j]&r);
            fixed.push_back(r);''')
s=s.replace('            fixed.pop_back();','''            fixed.pop_back();mandatoryIds.pop_back();
            for(auto h:mandatoryIds)if(!hits[h].test(i))--graphDeficit[h];''')
s=s.replace('        return search(avail,required);','''        std::vector<int> allRows=fixed;allRows.insert(allRows.end(),pool.begin(),pool.end());
        hits.resize(allRows.size());graphDeficit.resize(allRows.size());
        for(int h=0;h<int(allRows.size());h++){
            for(int i=0;i<int(pool.size());i++)if(allRows[h]&pool[i])hits[h].set(i);
            if(h<int(fixed.size())){mandatoryIds.push_back(h);for(int r:fixed)graphDeficit[h]+=!(r&allRows[h]);}
        }
        return search(avail,required);''')
(d/'layer.hpp').write_text(s)
src=(d/'exact.cpp').read_text().replace('using Bits=bitset<columns>;','')
groups=(96,192,384,768,1536,3060)
includes='\n'.join(f'namespace n{i} {{ constexpr int columns={i}; using Bits=bitset<columns>;\n#include "layer.hpp"\n}}' for i in groups)
src=src.replace('#include "pair_tail.hpp"',includes).replace('ExactTail tail;bool yes=tail.possible(H,options,55-int(H.size()),m);','''bool yes=false;long long nodes=0;std::vector<int>witness;
   auto check=[&](auto&tail){yes=tail.possible(H,options,55-int(H.size()),m);nodes=tail.nodes;if(yes)witness=tail.fixed;};
   '''+'else '.join(f'if(options.size()<={i}){{n{i}::ExactTail tail;check(tail);}} ' for i in groups)+'else assert(false);').replace("<<tail.nodes", "<<nodes").replace("assert(tail.fixed.size()==55)","assert(witness.size()==55)").replace("for(int x:tail.fixed)","for(int x:witness)")
(d/'layer.cpp').write_text(src)
for v in map(int,sys.argv[1:]):
 subprocess.run(['g++','-O3','-std=c++20','-march=native','-DFAST_TAIL_COUNTS','-DDYNAMIC_TAIL',f'-DBOARD={v}',d/'layer.cpp','-o',d/f'layer{v}'],check=True)
