"""Second class-mask search using pattern multiplicities and prefiltered counting domains."""
from pathlib import Path
import json,sys
from collections import Counter,defaultdict
from functools import lru_cache
from itertools import combinations
from trace_counts import physical,Q

def counts(d,t):
    K=physical(d)[t];beyond=max(r.bit_length() for r in K);C=Counter()
    for l in range(5):
        for part in combinations(range(beyond),l):
            tr=sum(2**i for i in part);m=sum(2**i for i,f in enumerate(K) if tr&f==0)
            if m.bit_count()>11:continue
            v=sum(tr==f&tr for f in K);u=[56,15-v,6-v,2-v,1][l]
            assert u>=0;C[m]+=u
    return C

def run(d):
    models={(x,y,z):(g,b) for x,y,z,g,b in json.loads((Q/'vega_models.json').read_text())}
    K=[counts(d,t) for t in range(len(physical(d)))];allm=(1<<d)-1
    @lru_cache(None)
    def choices(t,n,nfixed,needed):
        c=K[t];out=[]
        for tup in combinations(range(d),n):
            v=sum(1<<j for j in tup);a=c[v]
            if a>=nfixed and a+sum(c[v^(1<<j)]>0 for j in tup)>=needed:out.append(v)
        return tuple(out)
    @lru_cache(None)
    def test(t,patterns):
        src=[z[0] for z in patterns];opts=[choices(t,m.bit_count(),f,tot) for m,f,tot in patterns]
        if any(not o for o in opts):return False
        def dfs(pending,source,target):
            if not pending:return True
            k=min(pending,key=lambda i:len(pending[i]));m=src[k]
            required=[(m&s).bit_count() for s in source]
            for v in pending[k]:
                if required!=[(v&s).bit_count() for s in target]:continue
                parts=[z for s in source for z in [s&m,s&(allm^m)] if z]
                nxt=[z for s in target for z in [s&v,s&(allm^v)] if z]
                rem={i:[w for w in ws if (v&w).bit_count()==(m&src[i]).bit_count()] for i,ws in pending.items() if i!=k}
                if all(rem.values()) and dfs(rem,parts,nxt):return True
            return False
        return dfs(dict(enumerate(opts)),[allm],[allm])
    survivors=[];out=Counter();jobs=json.loads((Q/f'trace_counts_candidates_{d}.json').read_text())
    for x,y,z,j,a,t in jobs:
        G,models_b=models[x,y,z];b=models_b[j];origin=[k for k,num in enumerate(a) for _ in range(num)]
        nd=[sum(u*v for u,v in zip(A,b)) for A in G];adjstar=[sum(u*v for u,v in zip(A,a)) for A in G]
        not_used={i for i,k in enumerate(origin) if nd[k]==20 and adjstar[k]==0}
        hist=defaultdict(lambda:[0,0])
        for k,sz in enumerate(b):
            n=sz-a[k]
            if not n:continue
            nb=[i for i,c in enumerate(origin) if G[k][c]];s=sum(1<<i for i in nb)
            hist[s][1]+=n
            if nd[k]==19 or not not_used.intersection(nb):hist[s][0]+=n
        p=tuple(sorted((m,f,r) for m,(f,r) in hist.items()));answer=test(t,p);out[str(answer)]+=1
        if answer:survivors.append([x,y,z,j,a,t])
    print('whole cardinality prefilter remainder',len(jobs),'class histograms',test.cache_info(),'results',dict(out),flush=True)
    (Q/f'class_replay_survivors_{d}.json').write_text(json.dumps(survivors,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
