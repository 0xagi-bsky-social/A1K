"""Direct subset comparisons verify sample complete neighborhoods independently of the bit-column trace code."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import hashlib,json
p=Path(__file__).resolve().parent
def upper(H):
    sites=sorted(set.union(*H));n=len(H);assert n==19 and all(len(h)==4 for h in H)
    pairs=list(combinations(H,2));assert all(a&b for a,b in pairs)
    assert all(not(a&b==a&c==b&c) for a,b,c in combinations(H,3))
    cap={};miss={};local=Counter(a for h in H for a in h)
    for k in (1,2,3):
        for seq in combinations(sites,k):
            t=frozenset(seq)
            if any(a&b==t&a==t&b for a,b in pairs):continue
            missed=frozenset(i for i,h in enumerate(H)if not h&t)
            count=sum(t<=h for h in H)
            absolute=15+(count<=8) if k==1 else 6 if k==2 else 2
            fibre=((10 if count else 20),(3 if count else 6),(1 if count else 2))[k-1]
            v=min(absolute-count,fibre,1+len(missed))
            if v>0:cap[t]=v;miss[t]=missed
    universal={t for t in cap if not miss[t]}
    best=39+min(2,len(universal))+sum(v for t,v in cap.items() if miss[t])
    if best<55:return best
    peak={x for x in sites if local[x]<=8 and sum(v for t,v in cap.items() if x in t)>=16-local[x]}
    for h in H:
        for s in range(5):
            for col in combinations(h,s):
                C=set(col);included={t for t in cap if t&h and not t&C}
                val=38+sum(15-local[x]for x in C)+bool(C&peak)
                val+=min(2,len(included&universal))+sum(cap[t]for t in included-universal)
                best=min(best,val)
        if best<55:return best
    non=list(set(cap)-universal)
    def join(t,u):return bool(t&u or miss[t]&miss[u])
    for descending in [True,False]:
        order=sorted(non,key=lambda t:(cap[t],tuple(sorted(t))),reverse=descending)
        for index,t in enumerate(order):
            chosen=[t]
            for u in order[:index]+order[index+1:]:
                if all(join(u,v)for v in chosen):chosen.append(u)
            best=min(best,39+min(2,len(universal))+sum(cap[u]for u in non if u not in chosen))
            if best<55:return best
    return best

if __name__=='__main__':
    inventory={}
    for d in (9,10,11):
        raw=(p/f'second9_gen{d}.log').read_text().splitlines()
        rows=[line for line in raw if line.startswith('witness ')]
        checked=[];hist=Counter()
        for pos in sorted({i*(len(rows)-1)//23 for i in range(24)}):
            line=rows[pos];_,ix,*masks=line.split()
            H=[{i for i in range(14)if int(m)>>i&1} for m in masks]
            u=upper(H);hist[u]+=1;assert u<=54
            checked.append([pos,int(ix),u,hashlib.sha256(line.encode()).hexdigest()])
        inventory[d]=dict(marked=len(rows),checked=checked,upper_bounds=dict(hist))
    (p/'global19_reference.json').write_text(json.dumps(inventory,indent=1)+'\n')
    print('72 direct independent set-based extension certificates',[(d,inventory[d]['upper_bounds'])for d in inventory])
