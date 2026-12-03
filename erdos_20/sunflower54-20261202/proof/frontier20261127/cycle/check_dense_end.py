"""Replay the terminal packing and inventory step independently of the mask search."""
from collections import defaultdict,Counter
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json,sys
P=Path(__file__).resolve().parent;sys.path.insert(0,str(P.parents[1]/'frontier20261120_push'/'next'))
from catalogue import physical

def moment(K):return 3*len(K)**2+sum((6,0,-2)[(x&y).bit_count()] for x,y in combinations(K,2))

def main():
    orders=json.loads((P/'vega_models.json').read_text());sur=json.loads((P/'full_traces_14.json').read_text());direct=defaultdict(lambda:defaultdict(set))
    for u,v,w,j,a,t,r in sur:assert r is True;direct[u,v,w,j][tuple(a)].add(t)
    high=physical(14);peak={t:moment(high[t]) for t in {r[-2] for r in sur}};lower={d:max(map(moment,physical(d))) for d in range(3,14)}
    data=json.loads((P.parent/'board17_general/cases_56_14_0_1r.jsonl').read_text().splitlines()[0])
    done=dict(map(json.loads,(P.parent/'board17_general/cases_56_14_0_1r.jsonl').read_text().splitlines()));assert all(t in done and done[t]['open']==0 for t in peak)
    # Integer maximum point energy for each choice of ordinary site count and incidence sum.
    dp={(0,0):(0,())}
    for n in range(1,19):
        for s in range(3*n,13*n+1):
            opts=[(dp[n-1,s-d][0]+lower[d],(*dp[n-1,s-d][1],d)) for d in lower if (n-1,s-d) in dp];dp[n,s]=max(opts)
    tested=Counter();pending=0;final=set();details=[]
    for u,v,w,A,bs in orders:
        for j,b in enumerate(bs):
            groups=direct[u,v,w,j];ks=sorted(groups);HD=sum(sum(a*z for a,z in zip(r,b))*s for r,s in zip(A,b))//2
            for count in range(1,len(ks)+2):
                for choice in combinations_with_replacement(ks,count):
                    # With one high point, removing any row containing it would leave a degree-13 family of 55.
                    if any(sum(x[i] for x in choice)>(count-1)*b[i] for i in range(len(b))):continue
                    if any(sum(max(0,x+y-c) for x,y,c in zip(a,h,b))>6 for a,h in combinations(choice,2)):continue
                    assert count<=3
                    known=max(sum(a[i]*a[k]*A[i][k] for i,k in combinations(range(len(b)),2)) for a in choice)
                    needed=19152-12*min(556,HD-known);extra=sum(max(peak[t] for t in groups[a]) for a in choice)
                    for n in (17,18,19):
                        x=dp.get((n-count,224-14*count))
                        if x is None or x[0]+extra<needed:continue
                        tested[n,count]+=1;final.update(t for a in choice for t in groups[a]);details.append([u,v,w,j,n,count,needed]);pending+=int(n!=17 or any(done[t]['open'] for a in choice for t in groups[a]))
    assert tested=={(17,3):155} and pending==0
    rec={'degree_14_link_weights':peak,'physical_root_receipts':{t:done[t] for t in sorted(final)},'remaining_size_profiles_before_board':{'17 sites; three of degree fourteen and fourteen of degree thirteen':155},'open_cases':pending}
    (P/'dense_end.json').write_text(json.dumps(rec,indent=2)+'\n');print('replayed',dict(tested),'four exact roots',sorted(final),'pending',pending,flush=True)
if __name__=='__main__':main()
