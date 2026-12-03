"""Witness graphs forced by enlarging the seventeen-star beyond the global maximum degree."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
def valid(rows):return all((a&b)!=(a&c) or (a&b)!=(b&c) for a,b,c in combinations(rows,3))
def extensions(root):
    n=max(root).bit_length();out=[]
    for k in range(4):
        for vs in combinations(range(n),k):
            mask=sum(1<<i for i in vs)
            if mask in root:continue
            if all((r&mask)!=(s&mask) or (r&mask)!=(r&s) for r,s in combinations(root,2)):out.append(mask)
    extra=[a|sum(1<<(n+3*j+i) for i in range(3-a.bit_count())) for j,a in enumerate(out)]
    return [tuple(out[j] for j in s) for k in range(1,len(out)+1) for s in combinations(range(len(out)),k) if valid(tuple(root)+tuple(extra[j] for j in s))]
def add(N,root,Y,cap,baseof,toref,canon,fw,sc,G,im,put,removals=False,swap=False,flips=False,fresh=False,closed=False,latest=False):
    if swap:
        from exchange import catalogue
        gains={s:v[0] for s,v in catalogue(root,2).items()}
    else:gains={s:len(s) for s in extensions(root)}
    if flips:
        from forbidden_flips import alternatives
        for S in alternatives(root):
            if not any(set(t)<=set(S) for t in gains):
                gains[S]=0
    if fresh:
        from fresh_exchanges import alternatives
        for S in alternatives(tuple(root)):
            if not any(set(t)<=set(S) for t in gains):gains[S]=0
    if closed:
        from closed_exchanges import changes
        for S,want in changes(tuple(root),N,latest=latest).items():
            price=want-(N-54)
            if not any(set(t)<=set(S) and v>=price for t,v in gains.items()):gains[S]=max(gains.get(S,-99),price)
    allS=list(gains);lookup={frozenset(S):S for S in allS};todo=set(allS);number=0;induced=0
    while todo:
        S=min(todo,key=lambda s:(len(s),s))
        def translate(g):
            masks={im(t,g) for t in S}
            return lookup[frozenset(masks)]
        orbit={translate(g) for g in G};assert orbit<=todo;todo-=orbit
        group=[g for g in G if translate(g)==S];assert all(gains[other]==gains[S] for other in orbit);needed=N+gains[S]-54
        row=Counter();incident=defaultdict(Counter)
        for i,r in enumerate(Y):
            a=baseof[r];g=toref[r]
            for c in Y[i:]:
                if not any((r&u)==(c&u)==(r&c) for u in S):continue
                j=fw.get((a,canon[a][im(c,g)],0))
                if j is None:continue
                count=sc[j]*(1 if r==c else 2)
                row[j]-=count
                if removals:
                    incident[r][j]-=count
                    if r!=c:incident[c][j]-=count
        put(row,-2*needed);number+=1
        if removals:
            for t in Y:
                if cap[t]>=needed or t!=min(im(t,g) for g in group):continue
                restricted=row.copy();restricted.subtract(incident[t]);put(restricted,-2*(needed-cap[t]));induced+=1
    return dict(extension_sets=len(allS),subset_orbits=number,deleted_trace_tests=induced)
if __name__=='__main__':
    for a in range(11):
        root=tuple(map(int,(H.parent/f'first_{a}.txt').read_text().split()));S=extensions(root);print(a,'legal extensions',S)
