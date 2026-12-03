"""Literal mark bundles and complete pair-link shapes at low neighbors."""
from collections import Counter, defaultdict
from itertools import combinations
import json
from twenty_lowmarks import P,Q,B
from twenty_last import pair_graph

def build():
    tokens=[tuple(map(int,l.split())) for l in (Q/'next/tokens.txt').open()];ix={t:i for i,t in enumerate(tokens)}
    oriented=[tuple(map(int,l.split())) for l in (P/'low_oriented.txt').open()]
    high={(row[i],row[i+1]) for row in oriented for i in (1,3,5)}
    graphids={};hi={};lo={}; physical=Counter()
    for line in (Q/'next/all_links.txt').open():
        d,*rs=map(int,line.split())
        if d<3 or d>14:continue
        physical[d]+=1;span=max(rs).bit_length();at=[[] for _ in range(span)];tok=[]
        for i,r in enumerate(rs):
            ov=Counter(r&s for s in rs if s!=r)
            v=tuple(j for j in range(span) if r>>j&1)
            tag=(d,*sorted(4*ov[r^(1<<q)]+ov[1<<q] for q in v));tok.append(ix[tag])
            for q in v:at[q].append(i)
        w=sum(B(tokens[t]) for t in tok)
        if span>18:continue
        def graphid(q):
            g=tuple((cycle,len(seq)) for cycle,seq in pair_graph(rs,q,0))
            if g not in graphids:graphids[g]=len(graphids)
            return graphids[g]
        if d<=6:
            g=tuple(sorted(graphid(q) for q,li in enumerate(at) if li));k=(d,tuple(sorted(tok)),g)
            lo[k]=max(w,lo.get(k,0));continue
        opts=[]
        for q,li in enumerate(at):
            if li and all((tok[i],len(li)) in high for i in li):
                opts.append((sum(1<<i for i in li),(graphid(q),tuple(sorted(tok[i] for i in li)))))
        def go(start,used,marks):
            k=d,span,tuple(sorted(marks))
            hi[k]=max(w,hi.get(k,0))
            if len(marks)==4:return
            for j in range(start,len(opts)):
                mask,g=opts[j]
                if not used&mask:go(j+1,used|mask,marks+(g,))
        go(0,0,())
    out={'lo':[(list(k),w) for k,w in lo.items()],'hi':[(list(k),w) for k,w in hi.items()],'shapes':sorted(graphids,key=graphids.get)}
    (P/'nineteen_marks_bank.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('physical',dict(sorted(physical.items())),'low columns',len(lo),'high summaries',len(hi),'shapes',len(graphids),flush=True)
if __name__=='__main__':build()
