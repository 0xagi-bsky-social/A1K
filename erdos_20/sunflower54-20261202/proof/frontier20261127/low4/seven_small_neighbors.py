"""Seven non-cooccurring marked neighbors in actual 15-links."""
from pathlib import Path
from itertools import combinations
from collections import Counter
p=Path(__file__).resolve().parents[2]/'frontier20261120_push/next/all_links.txt'
fs={6:[],14:[],15:[]}
for l in p.open():
    d,*K=map(int,l.split())
    if d in fs:fs[d].append(K)
L=fs[6][231]
def slots(K):
    return [[i for i,e in enumerate(K) if e>>x&1] for x in range(max(K).bit_length()) if any(e>>x&1 for e in K)]
print('physical six-link',L,'neighbor multiplicities',sorted(map(len,slots(L))))
for d in [14,15]:
    peak=0;passing=[];tot=0
    for id,K in enumerate(fs[d]):
        sl=slots(K)
        # In this configuration every neighbor is a member of link 231 and
        # each small site therefore has multiplicity at most that seen in L.
        mm=max(map(len,slots(L)))
        words=[sum(1<<i for i in rows) for rows in sl if len(rows)<=mm]
        def search(i,used,k):
            if i==len(words):return k
            best=search(i+1,used,k)
            if not used&words[i]:best=max(best,search(i+1,used|words[i],k+1))
            return best
        best=search(0,0,0);peak=max(peak,best)
        if best>=7:passing.append((id,best))
    print('degree',d,'physical shapes',len(fs[d]),'max independent small neighbors',peak,'allow seven',passing)
