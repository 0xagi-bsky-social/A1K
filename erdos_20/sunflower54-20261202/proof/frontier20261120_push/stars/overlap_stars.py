"""Fit complete corner links to a prescribed closed overlap neighborhood."""
from overlap_cases import H,E,realize,positions
from itertools import permutations,combinations,product
from collections import Counter,defaultdict
from functools import cache
import json,sys
@cache
def rooted(d,sig):
    options=set()
    src=H/f'eligible_{d}.txt' if d>=10 else H.parent/'density'/f'all_low_{d}.txt'
    for line in src.read_text().splitlines():
        f=list(map(int,line.split()))
        for r in f:
            groups=defaultdict(list)
            for t in f:
                if t!=r:groups[t&r].append(t&~r)
            for p in permutations(positions(r)):
                if tuple(4*len(groups[r^(1<<j)])+len(groups[1<<j]) for j in p)!=sig:continue
                label=defaultdict(int);used=sorted(set(x for t in f for x in positions(t&~r)))
                for b,j in enumerate(p):
                    vs=groups[1<<j]
                    for t in vs:
                        for x in positions(t):label[x]|=1<<b
                    if len(vs)==2:label[(vs[0]&vs[1]).bit_length()-1]|=1<<(b+3)
                    for t in groups[r^(1<<j)]:label[t.bit_length()-1]|=1<<(b+6)
                order=sorted(used,key=lambda x:(label[x]==0,label[x],x))
                inv={x:b for b,x in enumerate(order)}
                extra=tuple(sorted(tuple(sorted(inv[x] for x in positions(m))) for m in groups[0]))
                options.add((tuple(label[x] for x in order),extra))
    return options
def extend(h,e,d,col,i,f,stop_at=0,ambient=18,quotient=False):
    other=[j for j in range(4) if j!=i];idx=[E.index((min(i,j),max(i,j))) for j in other]
    attr=idx+[6+x for x in idx]+[12+j for j in other]
    sig=tuple(4*h[j]+e[k] for j,k in zip(other,idx))
    fixed=tuple(f);s=max(fixed).bit_length();fg=[(a,b,a&b) for a,b in combinations(fixed,2)]
    grouped=defaultdict(list)
    for p in range(4,s):
        label=col[p-4] if p<len(col)+4 else 0
        grouped[sum(1<<q for q,t in enumerate(attr) if label>>t&1)].append(p)
    # Unassigned points with the same full column and the same membership in
    # every fixed row can be swapped while fixing the mark pointwise.
    word={p:(col[p-4] if p<len(col)+4 else 0,tuple((r>>p)&1 for r in fixed)) for p in range(4,s)} if quotient else {}
    opts=set();complete=True
    for labels,rows in rooted(d[i],sig):
        if Counter(x for x in labels if x)!={x:len(m) for x,m in grouped.items() if x}:continue
        closed=defaultdict(list)
        for r in rows:closed[max(r)].append(r)
        assign=[]
        def visit(k,taken,next_fresh,chosen):
            nonlocal complete
            if stop_at and len(opts)>=stop_at:
                complete=False;return
            if k==len(labels):
                opts.add(tuple(sorted(chosen)));return
            kind=labels[k];board=grouped[kind]
            candidates=board+([next_fresh] if kind==0 and next_fresh<ambient else [])
            tried=set()
            for pt in candidates:
                if (taken>>pt)&1:continue
                if quotient and pt<s:
                    if word[pt] in tried:continue
                    tried.add(word[pt])
                assign.append(pt);added=[];ok=True
                for tri in closed[k]:
                    t=(1<<i)|sum(1<<assign[x] for x in tri)
                    if any(t&a==z==t&b for a,b,z in fg):ok=False;break
                    if any(t&a==t&b==a&b for a in chosen+added for b in fixed):ok=False;break
                    if any(t&a==t&b==a&b for a,b in combinations(chosen+added,2)):ok=False;break
                    added.append(t)
                if ok:visit(k+1,taken|1<<pt,next_fresh+int(pt==next_fresh),chosen+added)
                assign.pop()
        visit(0,0,s,[])
        if not complete:break
    return sorted(opts),complete
def orbit_key(rows,col):
    # The four root sites stay fixed. Exterior points with equal membership column may permute.
    ext=tuple(tuple(p for p in positions(r) if p>=4) for r in rows)
    labels=tuple(col)+(0,)*(14-len(col))
    rowgroups=defaultdict(list)
    for j,r in enumerate(ext):rowgroups[(rows[j]&15,tuple(sorted(labels[p-4] for p in r)))].append(j)
    cols=tuple(sum(1<<j for j,r in enumerate(ext) if p+4 in r) for p in range(14))
    order=sorted(rowgroups);best=None
    for chunks in product(*(permutations(rowgroups[a]) for a in order)):
        seq=sum(chunks,());v=tuple(sorted((label,sum((z>>p&1)<<i for i,p in enumerate(seq))) for z,label in zip(cols,labels)))
        if best is None or v<best:best=v
    return best

def run(k,j,cap):
    n=15;a=json.loads((H/f'overlap_{n}.json').read_text());h,e,d,opts=a[k];sh=opts[j];f=realize(h,e,sh)
    for i in sorted(range(4),key=lambda i:-d[i]):
        r,full=extend(h,e,d,sh,i,f,cap)
        print(k,j,'corner',i,'d',d[i],'models',len(r),'complete',full,flush=True)
        if full:(H/f'corner_{n}_{k}_{j}_{i}.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
if __name__=='__main__':run(*(map(int,sys.argv[1:])))
