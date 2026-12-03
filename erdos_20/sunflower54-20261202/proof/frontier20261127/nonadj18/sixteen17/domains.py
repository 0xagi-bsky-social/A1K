"""Fixed complete rank-three 16-link, mobile 17-link. Preserve arbitrary original support."""
from pathlib import Path
from itertools import permutations,product,combinations
from functools import cache
from collections import Counter
import sys
H=Path(__file__).resolve().parent;BASE=H.parent
sys.path.insert(0,str(BASE.parent.parent/'frontier20261120_push'/'next'))
from catalogue import physical
sys.path.insert(0,str(BASE))
from catalogue_domains import components
order=(29,32,36,0,1)+tuple(i for i in range(37) if i not in (29,32,36,0,1))
def bit(xs):return sum(1<<x for x in xs)
def vertices(ff):return sorted({v for a in ff for v in range(a.bit_length()) if a>>v&1})
@cache
def autos(ff):
    v=vertices(ff);n=len(v);assert v==list(range(n))
    f=set(ff)
    deg=[sum(e>>i&1 for e in ff) for i in v]
    pairs=[[sum((e&((1<<a)|(1<<b)))==((1<<a)|(1<<b)) for e in ff) for b in v] for a in v]
    colors=deg
    while True:
        sig=[(colors[i],tuple(sorted((colors[j],pairs[i][j]) for j in v if i!=j))) for i in v]
        mp={x:k for k,x in enumerate(sorted(set(sig)))};next_=[mp[x] for x in sig]
        if len(set(colors))==len(set(next_)):break
        colors=next_
    colors=next_;dom=[[b for b in v if colors[b]==colors[a]] for a in v];sequence=sorted(v,key=lambda a:(len(dom[a]),-deg[a]))
    img={}
    out=[]
    def walk(t,remaining):
        if t==n:
            pi=tuple(img[a] for a in v)
            assert {bit(pi[a] for a in v if e>>a&1) for e in f}==f
            out.append(pi);return
        a=sequence[t]
        for b in dom[a]:
            if not(remaining>>b&1) or any(pairs[a][i]!=pairs[b][j] for i,j in img.items()):continue
            if any((((1<<a)|(1<<i)|(1<<j)) in f)!=(((1<<b)|(1<<img[i])|(1<<img[j])) in f) for i,j in combinations(img,2)):continue
            img[a]=b;walk(t+1,remaining^(1<<b));del img[a]
    walk(0,(1<<n)-1)
    return tuple(out)
@cache
def colors(n,group):
    powers=tuple(3**i for i in range(n));size=3**n
    seen=bytearray(size);out=[]
    images=[tuple(powers[pi[i]] for i in range(n)) for pi in group]
    for val in range(size):
        if seen[val]:continue
        w=tuple(val//p%3 for p in powers)
        if w.count(1)<=7 and w.count(2)<=7:out.append(w)
        nz=[(i,x) for i,x in enumerate(w) if x]
        for img in images:seen[sum(x*img[i] for i,x in nz)]=1
    return tuple(out)
def groupshape(link):
    blocks=components(link);sites=[];parts=[]
    for vv,ff in blocks:
        sites+=list(vv)
        group=autos(ff)
        parts.append(colors(len(vv),group))
    remap={v:i for i,v in enumerate(sites)}
    fixed=tuple(sorted(bit(remap[v] for v in vertices((e,))) for e in link))
    return parts,fixed,blocks
def write_nonadj(a,link):
    parts,fixed,blocks=groupshape(link);n=len(vertices(fixed))
    (H/f'first_{a}.txt').write_text(' '.join(map(str,fixed))+'\n')
    for b in (6,7):
        nboards=0
        with (H/f'boards_{a}_{b}.txt').open('w') as out:
            for words in product(*parts):
                if len(words)==2 and blocks[0][1]==blocks[1][1] and words[0]>words[1]:continue
                w=tuple(v for t in words for v in t)
                left=[i for i,t in enumerate(w) if t==1];right=[i for i,t in enumerate(w) if t==2]
                if len(left)>6 or len(right)>b:continue
                used=n;left+=list(range(used,used+6-len(left)));used=n+6-w.count(1)
                right+=list(range(used,used+b-len(right)));used=n+6-w.count(1)+b-w.count(2)
                print(used,*left,*right,file=out);nboards+=1
        print(a,b,nboards,[(len(e),len(v),len(autos(e))) for v,e in blocks],flush=True)
def main():
    data=physical(16)
    for i in (map(int,sys.argv[1:]) if len(sys.argv)>1 else order):write_nonadj(i,data[i])
if __name__=='__main__':main()
