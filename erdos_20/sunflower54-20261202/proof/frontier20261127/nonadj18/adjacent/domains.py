"""Enumerate pairs of rooted links with a common two-shadow at the other anchor."""
import sys
from pathlib import Path
from itertools import combinations,permutations,product
from functools import cache
from collections import Counter
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H.parent))
from supports import shape,model,size,aut,colors
def mask(s):return sum(1<<i for i in s)
@cache
def adjacent(kind,root):
    graph={tuple(x for x in face if x!=root) for face in shape[kind] if root in face}
    return frozenset(graph)
def vertices(graph):return sorted(set().union(*graph))
def rooted(types=model):
    roles=[]
    for i,both in enumerate(types):
        for h,near in enumerate(both):
            if h and both[0]==near:continue
            other=both[1-h];group=aut(near)
            sites=set(range(size(near)))
            while sites:
                v=min(sites); sites-={g[v] for g in group}
                graph=adjacent(near,v)
                roles.append((i,near,v,other,len(graph)))
    return roles
def pack(fs):return ' '.join(map(str,fs))+'\n'
def prepare(role):
    _,near,v,far,k=role
    g=adjacent(near,v);w=vertices(g)
    spare=[i for i in range(size(near)) if i!=v and i not in w]
    base={x:i for i,x in enumerate(w+spare)}
    shared=sorted(mask(base[x] for x in e) for e in g)
    group=[tuple(spare.index(pi[x]) for x in spare) for pi in aut(near) if pi[v]==v and all(pi[x]==x for x in w)]
    reduced={min(tuple(word[i] for i in perm) for perm in group) for word in product(range(3),repeat=len(spare))}
    ponly=[mask(base[x] for x in e) for e in shape[near] if v not in e]
    ponly+=[mask(len(base)+x for x in e) for e in shape[far]]
    assert len(ponly)+len(shared)==len(shape[near])+len(shape[far])
    return w,spare,shared,sorted(ponly),sorted(reduced)
def near_orient(role,shared):
    _,near,v,_,k=role
    g=adjacent(near,v);w=vertices(g);s=[x for x in range(size(near)) if x!=v and x not in w]
    tri={mask(t):i for i,t in enumerate(combinations(range(len(w)+len(s)),3))}
    patterns=set()
    for pi in permutations(range(len(w))):
        mapping=dict(zip(w,pi))
        if sorted(mask(mapping[x] for x in e) for e in g)!=shared:continue
        for su in permutations(range(len(w),len(w)+len(s))):
            mapping.update(zip(s,su))
            patterns.add(sum(1<<tri[mask(mapping[x] for x in e)] for e in shape[near] if v not in e))
    return sorted(patterns),len(s)
def main(target=None,source=None):
    roles=rooted(source) if source else rooted();cnt=Counter()
    target_roles=rooted(target) if target else roles
    if target:
        (H/"target_roles.txt").write_text("".join(" ".join(map(str,(b,*v)))+"\n" for b,v in enumerate(target_roles)))
    with (H/'tasks.txt').open('w') as ind,(H/'roles.txt').open('w') as labels:
        for a,r in enumerate(roles):print(a,*r,file=labels)
        for a,r in enumerate(roles):
            w,spare,shared,fixed,rs=prepare(r);wlen=len(w);near_fixed=len(w)+len(spare);n=near_fixed+size(r[3])
            for b,t in enumerate(target_roles):
                if not target and b<a:continue
                if (not target and not source and r[-1]<2) or r[-1]!=t[-1]:continue
                if len(vertices(adjacent(t[1],t[2])))!=wlen:continue
                opts,k=near_orient(t,shared)
                if not opts:continue
                name=f'{a}_{b}';sub=H/name;sub.mkdir(exist_ok=True)
                (sub/'shared').write_text(pack(shared));(sub/'fixed').write_text(pack(fixed))
                (sub/'near').write_text(pack(opts))
                B=size(t[3]);nboards=0
                with (sub/'boards').open('w') as out:
                    for s1,s2 in product(rs,colors(r[3])):
                        sw=s1+s2
                        left=[wlen+i for i,z in enumerate(sw) if z==1]
                        right=[wlen+i for i,z in enumerate(sw) if z==2]
                        if len(left)>k or len(right)>B:continue
                        used=n
                        while len(left)<k:left.append(used);used+=1
                        while len(right)<B:right.append(used);used+=1
                        print(used,*range(wlen),*left,*right,file=out)
                        nboards+=1
                print(name,t[3],wlen+k,B,file=ind)
                cnt[r[-1]]+=1
    print('roles',len(roles),('compatible ordered role pairs by codegree' if target else 'compatible unordered role pairs by codegree'),sorted(cnt.items()),'total',sum(cnt.values()))
if __name__=='__main__':main()
