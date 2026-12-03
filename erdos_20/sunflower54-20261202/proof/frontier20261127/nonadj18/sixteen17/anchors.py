"""Fix an arbitrary complete sixteen-link. Embed every compatible marked seventeen-link."""
from pathlib import Path
from itertools import combinations,permutations
from functools import cache
import sys
from domains import H,BASE,autos,physical,bit,vertices,colors,components
from supports import shape
from catalogue_domains import old
def import_seventeen():
    names=tuple(tuple(line.split()) for line in (BASE/'shapes17.txt').read_text().splitlines())
    for both,line in zip(names,(old/'eligible_17.txt').read_text().splitlines()):
        for name,(_,ff) in zip(both,components(map(int,line.split()))):
            if name not in shape:shape[name]={tuple(vertices((f,))) for f in ff}
ROLEFILE=BASE/'adjacent17'/'target_roles.txt'
REUSE=None
def face_size(nm):return max(max(e) for e in shape[nm])+1
def mv(e,mapping):return bit(mapping[v] for v in vertices((e,)))
@cache
def options(nm,v,common):
    f=shape[nm]
    g=tuple(e for e in f if v in e)
    if len(g)!=len(common):return (),0
    S=sorted(set(x for e in g for x in e if x!=v));n=face_size(nm)-1
    if len(S)!=len(vertices(common)):return (),0
    rem=sorted(set(range(n+1))-{v}-set(S));pos={bit(t):i for i,t in enumerate(combinations(range(n),3))}
    q=set()
    for pi in permutations(range(len(S))):
        lab=dict(zip(S,pi))
        if tuple(sorted(bit(lab[x] for x in e if x!=v) for e in g))!=common:continue
        for p2 in permutations(range(len(S),n)):
            lab.update(zip(rem,p2))
            q.add(sum(1<<pos[bit(lab[x] for x in e)] for e in f if v not in e))
    return tuple(sorted(q)),len(rem)
def write_word_chart(path,w,n,near,far,words):
    count=0
    with path.open('w') as fp:
        for col in words:
            l=[w+i for i,x in enumerate(col) if x==1];r=[w+i for i,x in enumerate(col) if x==2]
            if len(l)>near or len(r)>far:continue
            x=n;l+=list(range(x,x+near-len(l)));x=n+near-col.count(1)
            r+=list(range(x,x+far-len(r)));end=n+near-col.count(1)+far-col.count(2)
            print(end,*range(w),*l,*r,file=fp)
            count+=1
    return count
def main():
    import_seventeen()
    roles=[l.split() for l in ROLEFILE.read_text().splitlines()]
    for idx in map(int,sys.argv[1:]):
        sub=H/f'point_{idx}';sub.mkdir(exist_ok=True)
        source=tuple(sorted(physical(16)[idx]));vs=vertices(source);group=autos(source)
        roots=sorted({min(g[i] for g in group) for i in vs})
        with (sub/'tasks.txt').open('w') as master:
            for v in roots:
                pairs=tuple(sorted(e^(1<<v) for e in source if e>>v&1));w=vertices(pairs)
                free=[x for x in vs if x!=v and x not in w];N=len(w)+len(free)
                lab={x:i for i,x in enumerate(w+free)};shared=tuple(sorted(mv(e,lab) for e in pairs))
                freegroup=tuple(sorted({tuple(free.index(g[x]) for x in free) for g in group if g[v]==v and all(g[x]==x for x in w)}))
                words=colors(len(free),freegroup)
                fixed=sorted(mv(e,lab) for e in source if not(e>>v&1))
                assert len(fixed)+len(shared)==16
                for b,_,near,root,far,k in roles:
                    patches,h=options(near,int(root),shared)
                    if not patches:continue
                    name=f'{v}_{b}';d=sub/name;d.mkdir(exist_ok=True)
                    sz=face_size(far)
                    fname=f'chart_{v}_{h}_{sz}.txt';chart=sub/fname
                    if not chart.exists():
                        reference=(REUSE/f'point_{idx}'/fname) if REUSE else None
                        if reference is not None and reference.exists():chart.symlink_to(reference)
                        else:write_word_chart(chart,len(w),N,h,sz,words)
                    for fn,seq in [('near',patches),('shared',shared),('fixed',fixed)]:(d/fn).write_text(' '.join(map(str,seq))+'\n')
                    if not (d/'boards').exists():(d/'boards').symlink_to(Path('..')/fname)
                    print(name,far,len(w)+h,sz,file=master)
        print('type',idx,'automorphisms',len(group),'root orbit representatives',roots,'tasks',len((sub/'tasks.txt').read_text().splitlines()),flush=True)
if __name__=='__main__':main()
