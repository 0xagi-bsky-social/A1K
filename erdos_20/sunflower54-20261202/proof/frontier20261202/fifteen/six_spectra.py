"""Reconstruct all spectra allowed by the twelve actual neighbours of a degree-six site."""
from collections import Counter
from pathlib import Path
from itertools import combinations_with_replacement
from functools import cache
here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
data=q.parent/'frontier20261120_push/next/all_links.txt'
six=[tuple(map(int,line.split()[1:])) for line in data.open() if line.startswith('6 ')][231]

def groups(s,v):
    for rem in combinations_with_replacement(range(6,16),v-13):
        values=tuple(sorted([6,*[14]*s,*[15]*(12-s),*rem]))
        if sum(values)==220:yield values

def marks(K,j):
    edges=[r^(1<<j) for r in K if r>>j&1]
    if len(edges)==1:return 1
    if len(edges)==2 and not edges[0]&edges[1]:return 2
    return 0

def build_caps():
    sectors={}
    for line in data.open():
        d,*K=map(int,line.split())
        if d not in (14,15):continue
        masks=[sum(1<<i for i,r in enumerate(K) if r>>j&1) for j in range(max(K).bit_length())]
        budget=max(K).bit_length()
        for board in (17,18):
            if budget>=board:continue
            best=sectors.setdefault((d,board),set())
            def choose(i,used,s,t):
                best.add((s,t))
                if s+t>=6:return
                for j in range(i,len(masks)):
                    k=marks(K,j)
                    if k and not used&masks[j]:
                        choose(j+1,used|masks[j],s+(k==1),t+(k==2))
            choose(0,0,0,0)
    return sectors

def run():
    assert Counter(marks(six,j) for j in range(12))=={1:6,2:6}
    caps=build_caps()
    for n in (17,18):
        spectra=sorted(set(H for s in range(3) for H in groups(s,n)))
        remain=[]
        for H in spectra:
            k=H.count(6);ns=H.count(14)+H.count(15)
            # Each six visits twelve of these high points, with six single and six
            # disjoint-double marks. Two six-sites never share a row.
            feasible={(0,0)}
            for d in [x for x in H if x>=14]:
                choices=[(s,t) for s,t in caps[d,n] if s+t<=k and (ns>12 or s+t==k)]
                feasible={(x+s,y+t) for x,y in feasible for s,t in choices if x+s<=6*k and y+t<=6*k}
            if (6*k,6*k) in feasible:remain.append(H)
        print('sites',n,'all spectra',len(spectra),'after simultaneous six-mark positions',len(remain))
        print('six-count initial',dict(sorted(Counter(H.count(6) for H in spectra).items())),
              'remaining',dict(sorted(Counter(H.count(6) for H in remain).items())))
        (here/f'six_{n}.txt').write_text(''.join(' '.join(map(str,H))+'\n' for H in remain))
if __name__=='__main__':run()
