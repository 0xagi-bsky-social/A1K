"""Reconcile all p-bearing P9 configurations via labeled injections of the literal template."""
from itertools import permutations
from collections import Counter
from pathlib import Path
import json
from anchored9 import H,fileints,vertices,bit,expand,autos,setups
def projected_prices():
    F=H.parent/'full';answers={}
    for f in ['centered9_replay.log','centered9_profiles_replay.log']:
        for l in (F/f).read_text().splitlines():
            if not l.startswith('nine '):continue
            w=l.split();_,z,y=w[:3];i=w.index('price');j=w.index('need')
            cost,den,target=int(w[i+1]),int(w[i+2]),int(w[j+1])
            if cost<den*target:answers[int(z),int(y)]=(cost,den,target)
    return answers
def run():
    P9=[52,42,25,13,26,44,35,49,22]
    assert all(any((t&u)==u for t in P9) for u in (1<<i|1<<j for i in range(6) for j in range(i)))
    data=json.loads((H/'marked_centered9.json').read_text());prices=projected_prices()
    assert set(prices)=={(i,j) for i in range(11) for j in range(len(data[str(i)]))}
    results=Counter()
    for a in range(11):
        root=fileints(H.parent/f'first_{a}.txt');group=autos(root);N=len(vertices(root))
        def canon(q,R):
            return min((g[q],tuple(sorted(expand(t,g) for t in R))) for g in group)
        direct={tuple(z['key']):z for l in (H/f'centered_{a}.jsonl').read_text().splitlines() for z in [json.loads(l)]}
        multi={tuple(k):j for j,(F,K) in enumerate(data[str(a)]) for k in K}
        expected=set();sm=Counter()
        for k,n,one,common,extra in setups(a):
            q=k[1];old=[i for i in range(N) if i!=q]
            rows=tuple(expand(t,old)|(1<<q) for t in extra);expected.add(canon(q,rows));sm['orientation cases']+=1
            z=direct[k];assert z['goal']==55-17-(15 if a==2 else 14)+len(common)
            if z['cost']<z['goal']*z['den']:sm['direct strict prices']+=1
            else:
                j=multi[k];ms=data[str(a)][j][0];assert tuple(ms)==min(tuple(sorted(expand(t,g) for t in rows)) for g in group)
                assert prices[a,j][2]==38-len(ms);sm['transferred to marked model']+=1
        actual=set(); seen=set()
        for q in range(N):
            c={r^(1<<q) for r in root if r>>q&1};near=vertices(c)
            for p in range(6):
                src=[i for i in range(6) if i!=p]
                incident=[tuple(src.index(i) for i in src if t>>i&1) for t in P9 if t>>p&1]
                extra=[tuple(src.index(i) for i in src if t>>i&1) for t in P9 if not t>>p&1]
                for vals in permutations(near,5):
                    sm['literal injections']+=1
                    if not all(bit(vals[i] for i in pair) in c for pair in incident):continue
                    rows=tuple(sorted((1<<q)|bit(vals[i] for i in tri) for tri in extra))
                    if (q,rows) not in seen:
                        seen.add((q,rows));actual.add(canon(q,rows))
        assert actual==expected
        sm['literal distinct marked families']=len(seen);sm['complete orbit classes']=len(actual);results+=sm
        print('type',a,dict(sm),flush=True)
    print('combined',dict(results),'strict marked charts',len(prices),'unresolved 0',flush=True)
if __name__=='__main__':run()
