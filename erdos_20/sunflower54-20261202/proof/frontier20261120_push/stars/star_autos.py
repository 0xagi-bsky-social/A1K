"""All ground automorphisms from a finite literal family of triples."""
from itertools import combinations
from functools import cache
from collections import Counter,defaultdict
def autos(f):
    f=set(f);n=max(f).bit_length()
    deg=[sum(r>>i&1 for r in f) for i in range(n)]
    pair=[[sum((r>>i)&(r>>j)&1 for r in f) for j in range(n)] for i in range(n)]
    sig=[]
    for i in range(n):sig.append((deg[i],tuple(sorted((deg[j],pair[i][j]) for j in range(n)))))
    labels=list(range(n))
    labels.sort(key=lambda i:(sig.count(sig[i]),-deg[i],i))
    ans=[];mp=[-1]*n
    def extend(k,free):
        if k==n:ans.append(tuple(mp));return
        i=labels[k]
        for j in range(n):
            if not free>>j&1 or sig[i]!=sig[j]:continue
            if any(pair[i][h]!=pair[j][mp[h]] for h in labels[:k]):continue
            if any(((1<<i|1<<u|1<<v) in f)!=((1<<j|1<<mp[u]|1<<mp[v]) in f) for u,v in combinations(labels[:k],2)):continue
            mp[i]=j;extend(k+1,free^(1<<j));mp[i]=-1
    extend(0,(1<<n)-1)
    assert ans and all({sum(1<<a[j] for j in range(n) if r>>j&1) for r in f}==f for a in ans)
    return ans
if __name__=='__main__':
    from pathlib import Path
    for d in (15,16):
        vals=[]
        for i,line in enumerate((Path(__file__).resolve().parent/f'eligible_{d}.txt').read_text().splitlines()):
            f=list(map(int,line.split()));vals.append((i,max(f).bit_length(),len(autos(f))))
        print(d,vals)
