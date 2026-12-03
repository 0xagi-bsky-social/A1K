"""Read incidence classes of point links and their vertex-rooted row signatures."""
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
def signatures(v):
    allstars=[]
    tokens=set()
    for d in range(6,17):
        p=(here.parent/'density'/f'all_low_{d}.txt') if d<=9 else here/f'eligible_{d}.txt'
        for line in p.read_text().splitlines():
            fs=list(map(int,line.split()))
            if max(fs).bit_length()>v-1:continue
            if d==9 and all(x&y for x,y in combinations(fs,2)):continue
            ds=[];e=P=0
            for r in fs:
                isec=Counter(r&x for x in fs if x!=r)
                es=isec[0];tp=sum(isec[z] for z in isec if z.bit_count()==2);e+=es;P+=tp
                if es>8 or d+es<7 or d+es>24:break
                sig=[]
                for j in range(r.bit_length()):
                    if r>>j&1:
                        h=isec[r^(1<<j)];pair=isec[1<<j]
                        assert 0<=h<=1 and 0<=pair<=3
                        sig.append(4*h+pair)
                tok=(d,*sorted(sig))
                ds.append(tok)
            if len(ds)<d:continue
            tokens.update(ds)
            val=3*d*d+3*e-P
            special=(d==16 and (e!=96 or P!=48))
            allstars.append((d,val,special,tuple(sorted(ds))))
    return allstars, sorted(tokens)
if __name__=='__main__':
    v=int(sys.argv[1]);stars,tokens=signatures(v)
    lookup={t:i for i,t in enumerate(tokens)}
    (here/f'tokens_{v}.txt').write_text(''.join(' '.join(map(str,t))+'\n' for t in tokens))
    stars=sorted(set((d,w,s,tuple(lookup[t] for t in ts)) for d,w,s,ts in stars))
    (here/f'stars_{v}.txt').write_text(''.join(' '.join(map(str,(d,w,int(s),*ts)))+'\n' for d,w,s,ts in stars))
    print(v,'distinct degree and token multisets',len(stars),'tokens',len(tokens),Counter(d for d,*_ in stars))
