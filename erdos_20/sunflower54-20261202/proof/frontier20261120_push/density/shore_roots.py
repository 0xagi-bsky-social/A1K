from twenty_ambient import ROOT,center,autos,sites,mask
from itertools import combinations
def produce():
    out=[]
    for d in range(10,17):
        for m,line in enumerate((ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines()):
            fs=center(d,m);s=max(fs).bit_length()
            if d==16 and max(sum(not a&b for a in fs) for b in fs)<8:continue
            # Only d=15,16 requests need compressed roots below twelve.
            if d<15:continue
            seen=set()
            for k in range(5):
                if 4-k>17-s:continue
                for t in combinations(range(s),k):
                    z=mask(t)
                    if z in seen:continue
                    orb={mask(p[j] for j in t) for p in autos_cached(fs)};seen.update(orb)
                    r=min(orb)|mask(range(s,s+4-k));nh=sum(not r&a for a in fs)
                    out.append((d,m,r,nh))
    return out
from functools import cache
autos_cached=cache(autos)
if __name__=='__main__':
    from sys import argv
    ans=produce();text=''.join(' '.join(map(str,t))+'\n' for t in ans)
    out=ROOT/'shore_roots.txt'
    if len(argv)>1:assert out.read_text()==text
    else:out.write_text(text)
    print('all marked center/root positions',len(ans),'k≥10',sum(t[3]>=10 for t in ans),flush=True)
