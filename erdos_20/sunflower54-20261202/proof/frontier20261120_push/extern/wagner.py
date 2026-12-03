"""Canonical Wagner blow-ups rooted at a maximum-weight consecutive triple."""
from itertools import product
from functools import lru_cache
import json
from pathlib import Path
P=Path(__file__).resolve().parent

def rooted():
    results=[]
    def visit(a,total):
        if len(a)==8:
            if total!=28 or sum(a[:3])!=11:return
            triples=[sum(a[(i+j)%8] for j in range(3)) for i in range(8)]
            if max(triples)>11:return
            degree=[sum(a[(i+j)%8] for j in (3,4,5)) for i in range(8)]
            if sum(x*y for x,y in zip(a,degree))!=304:return
            results.append((a,degree,[i for i,v in enumerate(triples) if v==11]));return
        for v in range(12):
            if total+v>28:break
            if len(a)==2 and total+v!=11:continue
            if len(a)>=2 and sum(a[-2:])+v>11:break
            visit(a+[v],total+v)
    visit([],0)
    return results

if __name__=='__main__':
    ws=rooted()
    print('rooted labelled',len(ws))
    print('anchored first triads',sorted({tuple(r[:3]) for r,_,_ in ws}))
    print('maximum independent triad counts',sorted({len(j) for _,_,j in ws}))
    (P/'wagner.json').write_text(json.dumps(ws,separators=(',',':'))+'\n')

def attach(bags,D,starts):
    from itertools import combinations
    T=[sum(1<<((s+j)%8) for j in range(3)) for s in range(8)]
    I=[h for h in range(1,256) if any(h&t==h for t in T)]
    # Count the independent X-side rows selecting each maximum triad.
    lower=[];upper=[]
    for h in I:
        lower.append(sum(bags[i] for i in range(8) if h>>i&1))
    required=[sum(1<<j for j,s in enumerate(starts) if h&T[s]) for h in I]
    near=[sum(1<<j for j,s in enumerate(starts) if T[s]>>i&1) for i in range(8)]
    assignments=[]
    def go(c,rest):
        if len(c)==len(starts)-1:
            nc=c+[rest]
            dx=[sum(nc[j] for j in range(len(nc)) if M>>j&1) for M in near]
            if any(not 13<=d+z<=20 for d,z in zip(D,dx)):return
            for h,b in zip(required,lower):
                if sum(nc[j] for j in range(len(nc)) if h>>j&1)<b:return
            full=[0]*8
            for j,s in enumerate(starts):full[s]=nc[j]
            assignments.append(full)
            return
        for v in range(rest+1):
            if v and any(v>20-D[i] for i in range(8) if T[starts[len(c)]]>>i&1):break
            go(c+[v],rest-v)
    go([],20)
    return assignments
