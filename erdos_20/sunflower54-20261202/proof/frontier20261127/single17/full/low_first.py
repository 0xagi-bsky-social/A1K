"""Ordinary trace upper with the marked 7-link of a near vertex in a complete 17-link."""
from ast import literal_eval
from collections import Counter
from pathlib import Path
import re,sys
import first
from pricing import solve
H=Path(__file__).resolve().parent
def read_role(idx,seq,file,N=55,d=7):
    l=[s for s in Path(file).read_text().splitlines() if s.startswith(f'align {N} {d} {idx} ')][seq]
    match=re.fullmatch(fr'align {N} {d} (\d+) (\d+) (\(.*?\)) (\d+) (\[.*?\]) (\{{.*?\}}) (\[.*?\])',l);assert match
    _,q,F,p,m,M,limits=match.groups();q=int(q);F=literal_eval(F);p=int(p);m=dict(literal_eval(m));M=literal_eval(M);limits=literal_eval(limits)
    K=tuple(map(int,(H.parent/f'first_{idx}.txt').read_text().split()))
    common_mask=sum(1<<i for i in m.values())
    required=Counter(sum(1<<site for it,site in m.items() if t>>it&1) for t in F if not(t>>p&1))
    low={a:(10 if (N,d)==(56,9) else 7) for a in m}
    for t,dm in zip(F,limits):
        nt=tuple(int(it) for it in M if t>>it&1 and it!=p)
        for it in nt:
            if it in low:low[it]=max(low[it],14-dm+sum(14-M[s] for s in nt if s!=it))
    ranges={q:(d,d),**{m[it]:(low[it],M[it]) for it in m}}
    assert all(lo<=hi for lo,hi in ranges.values())
    return q,common_mask,required,ranges
def run(idx,seq,file):
    q,common_mask,required,ranges=read_role(idx,seq,file)
    print('root',idx,'pinned seven-site',q,'required ordinary traces',dict(required),'degree ranges',ranges,flush=True)
    first.pinned=q,common_mask,required,ranges
    sys.argv.extend(['--ext8','--tight','--nine','--entire','--local','--c62','--c61','--c60','--ten-eight','--pair8','--local60'])
    C,A,B,goal=first.build(idx,'free',0,55)
    print('traces, cuts, hulls',len(C),len(A),[(len(v),m.shape[0]) for v,m in B],flush=True)
    u,d=solve(A,C,B,H/(f'low_first_{idx}_{q}_{seq}'+('_linear' if '--linearlow' in sys.argv else '')+'.json'),goal,'--check' in sys.argv,[])
    print('upper',u,'den',d,'required',goal,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
