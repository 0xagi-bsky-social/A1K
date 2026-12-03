"""Check relative color coverage, independent census totals, and all residual price certificates."""
from pathlib import Path
from collections import Counter
import sys,json
from functools import cache
from itertools import combinations
from math import comb
from independent import points,group_check,shift,fileints,allowed,by_n,maskbits,faces,verify_prices
from domains import H,BASE,autos,physical,components
def run(a,weights_only=False):
    p=tuple(physical(16)[a]);blocks=components(p);groups=[]
    lab={v:i for i,v in enumerate(v for vs,_ in blocks for v in vs)}
    fixed=tuple(sorted(shift(e,lab) for e in p));assert tuple(fileints(H/f'first_{a}.txt'))==fixed;n=len(points(fixed))
    for _,edges in blocks:
        group=autos(edges);group_check(group,edges)
        def table(gg):
            @cache
            def rep(w):
                orbit={tuple(w[i] for i in pi) for pi in gg}
                return min(orbit),len(orbit)
            return rep
        groups.append(table(group))
    boards={}
    for k in (6,7):
        seen=set();count=Counter();board=[]
        for line in (H/f'boards_{a}_{k}.txt').read_text().splitlines():
            N,*labs=map(int,line.split());X,Y=labs[:6],labs[6:]
            assert len(Y)==k and len(set(labs))==len(labs) and set(range(n))|set(labs)==set(range(N))
            w=tuple(int(i in X)+2*int(i in Y) for i in range(n))
            z=0;reprs=[];weight=1
            for table,(vv,_) in zip(groups,blocks):
                rank,wt=table(w[z:z+len(vv)]);z+=len(vv);reprs.append(rank);weight*=wt
            if len(blocks)==2 and blocks[0][1]==blocks[1][1]:
                if reprs[0]!=reprs[1]:weight*=2
                reprs.sort()
            key=tuple(reprs);assert key not in seen;seen.add(key)
            count[w.count(1),w.count(2)]+=weight;board.append((N,X,Y))
        assert count=={(x,y):comb(n,x)*comb(n-x,y) for x in range(7) for y in range(k+1) if x+y<=n}
        boards[k]=board
    if weights_only:
        second=[list(fileints(H/f'multiverify_{a}_{b}.log')) for b in range(11)]
        assert all(row[6]<22 for row in second)
        print('fixed sixteen',a,'two-component cover sizes',len(boards[6]),len(boards[7]),'independent outsider ceilings',[row[6] for row in second],flush=True)
        return
    stats=Counter()
    for b,line in enumerate((BASE/'shapes17.txt').read_text().splitlines()):
        l,r=line.split();k=7 if r=='q' or r.startswith('seven_') else 6
        raw=(H/f'batch_{a}_{b}.log').read_text().splitlines();summary=raw[-1].split()
        alt=list(fileints(H/f'multiverify_{a}_{b}.log'))
        assert list(map(int,(summary[j] for j in (2,3,5,7,9,11,15))))==alt and int(summary[13])==0
        expected={tuple(map(int,s.split()[1:4])):int(s.split()[4]) for s in raw[:-1]}
        if expected:proof={tuple(obj['case']):obj for s in (H/f'outside_{a}_{b}.jsonl').read_text().splitlines() for obj in (json.loads(s),)}
        else:proof={}
        assert set(proof)==set(expected)
        for (bid,j,i),ub in expected.items():
            N,X,Y=boards[k][bid];ff=faces(fileints(BASE/f'orient_{l}.txt')[j],X)+faces(fileints(BASE/f'orient_{r}.txt')[i],Y)
            TT,M,_=by_n(N)
            for edge in ff:M&=allowed(N,fixed,edge)
            assert not M&1
            good=[TT[t] for t in maskbits(M)]
            def cap(t,D):
                return 1 if t.bit_count()==4 else max(0,{1:D,2:6,3:2}[t.bit_count()]-sum(t&v==t for v in fixed+ff))
            assert sum(cap(t,20) for t in good)==ub
            T=sorted(t for t in good if cap(t,18)>0);weights=[cap(t,18) for t in T]
            obj=proof[(bid,j,i)]
            if 'prices' not in obj:stats['open']+=1;continue
            verify_prices([v|1<<25 for v in fixed]+[v|1<<26 for v in ff],T,weights,obj,22);stats['prices']+=1
        stats['pairs']+=1;stats['layouts']+=alt[3];stats['traces']+=alt[4]
    print('fixed sixteen',a,'noncooccurring',dict(stats),flush=True)
if __name__=='__main__':
    for i in (int(v) for v in sys.argv[1:] if v!="--weights-only"):run(i,"--weights-only" in sys.argv)
