"""Reconstruct large two-overlap neighborhoods, up to exterior-site permutations."""
from dense_row import H,join,positions
from array import array
from collections import Counter,defaultdict
from functools import cache
from itertools import combinations,permutations,product
import json,sys
E=tuple(combinations(range(4),2))
P=tuple(permutations(range(4)))
def inputs(target):
    tokens=[tuple(map(int,l.split())) for l in (H/'tokens_18.txt').read_text().splitlines()]
    rows=array('H');rows.frombytes((H/'rows_18.bin').read_bytes())
    matching=defaultdict(set);count=0
    for j in range(0,len(rows),4):
        ts=[tokens[i] for i in rows[j:j+4]]
        if sum(d==16 for d,*_ in ts)>1:continue
        nh=sum(x//4 for t in ts for x in t[1:]);ne=sum(x%4 for t in ts for x in t[1:])
        assert nh%3==ne%2==0
        if nh//3+ne//2+1!=target:continue
        count+=1
        for p in set(permutations(ts)):
            matching[tuple(t[1:] for t in p)].add(tuple(t[0] for t in p))
    seen=set();out=[]
    for h in product(range(2),repeat=4):
        for es in product(range(4),repeat=6):
            if sum(h)+sum(es)+1!=target or (h,es) in seen:continue
            ed=dict(zip(E,es))
            def edge(i,j):return ed[min(i,j),max(i,j)]
            stabs=[]
            for p in P:
                v=tuple(h[i] for i in p),tuple(edge(p[i],p[j]) for i,j in E)
                seen.add(v)
                if v==(h,es):stabs.append(p)
            sig=tuple(tuple(sorted(4*h[j]+edge(i,j) for j in range(4) if j!=i)) for i in range(4))
            for d in sorted(matching.get(sig,())):
                if any(tuple(d[i] for i in p)<d for p in stabs):continue
                out.append((h,es,d))
    return count,out
@cache
def corners(d):
    index=defaultdict(set)
    source=(H/f'eligible_{d}.txt') if d>=10 else (H.parent/'density'/f'all_low_{d}.txt')
    for line in source.read_text().splitlines():
        f=list(map(int,line.split()))
        for r in f:
            subsets=defaultdict(list)
            for t in f:
                if t!=r:subsets[t&r].append(t&~r)
            for p in permutations(positions(r)):
                sig=tuple(4*len(subsets[r^(1<<j)])+len(subsets[1<<j]) for j in p)
                a=defaultdict(int)
                for m,j in enumerate(p):
                    vs=subsets[1<<j]
                    for t in vs:
                        for x in positions(t):a[x]|=1<<m
                    if len(vs)==2:
                        mid=vs[0]&vs[1];assert mid.bit_count()==1
                        a[mid.bit_length()-1]|=1<<(3+m)
                    if len(vs)==3:assert (vs[0]|vs[1]|vs[2]).bit_count()==3
                    for t in subsets[r^(1<<j)]:
                        assert t.bit_count()==1
                        a[t.bit_length()-1]|=1<<(6+m)
                index[sig].add(tuple(sorted(a.values())))
    return index
@cache
def local(d,i,sig):
    other=[j for j in range(4) if j!=i];ee=[E.index(tuple(sorted((i,j)))) for j in other]
    mapping=ee+[6+e for e in ee]+[12+j for j in other]
    def remap(x):return sum(1<<mapping[b] for b in positions(x))
    return tuple(sorted({tuple(sorted(map(remap,shape))) for shape in corners(d).get(sig,())}))
def realize(h,es,col):
    b=[sum(1<<(j+4) for j,x in enumerate(col) if (x>>i)&1) for i in range(16)]
    rows=[15]
    for z,(i,j) in enumerate(E):
        n=es[z];v=b[z];center=b[z+6]
        if n==0:opts=[]
        elif n==1:opts=[v]
        elif n==2:opts=[center|(1<<x) for x in positions(v&~center)]
        else:opts=[v^(1<<x) for x in positions(v)]
        assert len(opts)==n and all(x.bit_count()==2 for x in opts)
        rows.extend((1<<i)|(1<<j)|x for x in opts)
    for j,on in enumerate(h):
        if on:
            assert b[12+j].bit_count()==1
            rows.append((15^(1<<j))|b[12+j])
    return tuple(rows)
def shapes(h,es,d):
    ed=dict(zip(E,es));options={};fields={}
    for i in range(4):
        other=[j for j in range(4) if j!=i]
        es_at=[ed[min(i,j),max(i,j)] for j in other]
        options[i]=local(d[i],i,tuple(4*h[j]+n for j,n in zip(other,es_at)))
        idx=[E.index((min(i,j),max(i,j))) for j in other]
        fields[i]=sum(1<<x for x in idx+[x+6 for x in idx]+[12+j for j in other])
    seen=0;cur={()}
    for i in sorted(range(4),key=lambda i:(len(options[i]),i)):
        cur={z for a in cur for b in options[i] for z in join(a,b,seen,fields[i])}
        if not cur:break
        seen|=fields[i]
    out=[]
    for a in sorted(cur):
        f=realize(h,es,a)
        if all(not (x&y==y&z==x&z) for x,y,z in combinations(f,3)):out.append(a)
    return out
def main(target):
    count,bases=inputs(target)
    print('target',target,'distinct token multisets',count,'marked templates',len(bases),flush=True)
    data=[]
    cachefile=H/f'overlap_{target}.partial.jsonl'
    if target<=14 and cachefile.exists():
        data=[json.loads(line) for line in cachefile.read_text().splitlines() if line.strip()]
        assert [(tuple(h),tuple(e),tuple(d)) for h,e,d,_ in data]==bases[:len(data)]
    for i,(h,e,d) in enumerate(bases[len(data):],start=len(data)):
        possible=shapes(h,e,d);data.append([h,e,d,possible])
        if target<=14:
            with cachefile.open('a') as out:out.write(json.dumps(data[-1],separators=(',',':'))+'\n')
            if i%128==127:join.cache_clear()
        print(h,e,d,len(possible),flush=True)
    (H/f'overlap_{target}.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('total',sum(len(row[-1]) for row in data),flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
