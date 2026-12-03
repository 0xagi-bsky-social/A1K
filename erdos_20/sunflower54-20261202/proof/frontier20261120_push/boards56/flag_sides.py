"""Common incidence of a whole six-site internal pattern and individual complete point links."""
from itertools import combinations
from collections import Counter,defaultdict
from functools import cache
def build_marks(root,q,stab,labs,im):
    @cache
    def signature(t):
        return min(tuple(sorted(im(w,g) for w in t)) for g in stab)
    def from_pattern(p):
        marks=tuple(sorted({(1<<q)|sum(1<<labs[j] for j in range(5) if v>>j&1) for v in p[::4] if v.bit_count()==3}))
        return signature(marks)
    return signature,from_pattern
def join_blocks(blocks,G,root,sites,Y,ix,units,im,flags,side_masks,all_marks):
    todo={63,4032}
    while todo:
        side=min(todo);orb={im(side,g) for g in G};todo-=orb
        labels=tuple(j for j in range(12) if side>>j&1)
        codes=tuple(sum(1<<i for i in z) for z in combinations(labels,4));p_rows=tuple((4096|f) for f in root if f&side==f)
        def sf(a,b,c):return (a&b)==(a&c)==(b&c)
        pairbad=[(1<<i)|(1<<j) for i,j in combinations(range(15),2) if any(sf(codes[i],codes[j],z) for z in p_rows)]
        trbad=[(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(15),3) if sf(codes[i],codes[j],codes[k])]
        required=sum(1<<j for j,w in enumerate(codes) if w in all_marks)
        by=defaultdict(Counter);out=set()
        for q in labels:
            rep,g,sig=sites[q]
            for k,iv in flags[rep].items():by[rep,k][iv]+=1
        for mask in (range(1) if side in side_masks else range(1<<15)):
            if mask&required!=required or any(mask&f==f for f in pairbad) or any(mask&f==f for f in trbad):continue
            pat=Counter()
            for q in labels:
                rep,g,sig=sites[q];I=tuple(sorted(im(s,g) for j,s in enumerate(codes) if mask>>j&1 and s>>q&1));k=sig(I)
                if k not in flags[rep]:break
                pat[rep,k]+=1
            else:out.add(tuple(sorted(pat.items())))
        labels=sorted(by);idx={k:i for i,k in enumerate(labels)};blocks.append(([tuple(sorted(by[k].items())) for k in labels],sorted(tuple((idx[k],c) for k,c in opt) for opt in out)))
