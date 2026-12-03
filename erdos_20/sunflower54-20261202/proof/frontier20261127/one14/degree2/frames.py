from collections import Counter,defaultdict
from itertools import permutations,combinations_with_replacement
from pathlib import Path
P=Path(__file__).resolve().parent

def frames(ov):
    R=15;S=113 if ov==1 else 51;n=(R|S).bit_length()
    pp=[]
    for pi in permutations(range(n)):
        def renamed(m):return sum(1<<pi[i] for i in range(n) if (m>>i)&1)
        if pi[0]==0 and {renamed(R),renamed(S)}=={R,S}:pp.append(tuple(renamed(m) for m in range(1<<n)))
    groups=defaultdict(list)
    for j,l in enumerate((P/f'lowtwo_pair_surviving_frames{ov}.txt').open()):
        v=list(map(int,l.split()));f=dict(zip(v[::2],v[1::2]));k=min(tuple(sorted((pi[m],v) for m,v in f.items() if v)) for pi in pp);groups[k].append(j)
    return groups
if __name__=='__main__':
    for ov in [2,1]:
        for i,(pat,labels) in enumerate(frames(ov).items()):
            q=P/f'ov{ov}_{i}.txt';q.write_text(''.join(f'{x} {v}\n' for x,v in pat));print(ov,i,labels,pat,flush=True)
