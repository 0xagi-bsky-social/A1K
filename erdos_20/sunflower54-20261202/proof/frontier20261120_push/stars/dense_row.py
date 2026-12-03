"""Glue the four local exact degree-two intersection stars for a nineteen-neighbor row."""
from pathlib import Path
from collections import Counter,defaultdict
from itertools import combinations,permutations,product
from functools import cache
import sys,json
H=Path(__file__).resolve().parent
edges=list(combinations(range(4),2));fields=edges+[(1,2,3),(0,2,3)]
def positions(r):return [i for i in range(r.bit_length()) if r>>i&1]
def summarize(rows,i):
    attrs=defaultdict(set)
    for tr,q in rows:
        if len(tr)==2:attrs[fields.index(tuple(tr))].update(q)
        if len(tr)==3:attrs[fields.index(tuple(tr))].update(q)
    outside=sorted(set.union(set(),*attrs.values()))
    return tuple(sorted(sum(1<<j for j,s in attrs.items() if p in s) for p in outside))
def local(d,i):
    stars=[list(map(int,l.split())) for l in (H/f'eligible_{d}.txt').read_text().splitlines()]
    shapes=set()
    js=[j for j in range(4) if j!=i]
    for f in stars:
        for r in f:
            stats=Counter(r&v for v in f if v!=r)
            for dom in permutations(positions(r)):
                if any(stats[1<<k]!=(1 if set((i,j))=={0,1} else 3) or stats[r^(1<<k)]!=int(j<2) for j,k in zip(js,dom)):continue
                mp=dict(zip(dom,js));rec=[]
                for v in f:
                    t=r&v;k=t.bit_count()
                    if k not in (1,2):continue
                    loc=sorted([i]+[mp[z] for z in positions(t)]);rec.append((loc,positions(v&~r)))
                shapes.add(summarize(rec,i))
    return sorted(shapes)
def actual(col):
    bs=[tuple(j+4 for j,x in enumerate(col) if x>>i&1) for i in range(8)]
    rows=[15]
    for loc,b in zip(fields,bs):
        if len(loc)==3:opts=[b]
        elif loc==(0,1):opts=[b]
        else:opts=combinations(b,2)
        for tail in opts:rows.append(sum(1<<j for j in (*loc,*tail)))
    assert len(rows)==19 and all(r.bit_count()==4 for r in rows)
    return tuple(rows)

@cache
def join(old,new,oldfields,newfields):
    overlap=oldfields&newfields;d=defaultdict(lambda:([],[]))
    for a in old:d[a&overlap][0].append(a)
    for a in new:d[a&overlap][1].append(a)
    blocks=[]
    for trace,(xs,ys) in d.items():
        if trace and len(xs)!=len(ys):return ()
        if not trace:
            # Pad both submultisets up to fourteen exterior slots in total.
            slots=14-sum(len(a) for tr,(a,b) in d.items() if tr)
            if len(xs)>slots or len(ys)>slots:return ()
            xs=xs+[0]*(slots-len(xs));ys=ys+[0]*(slots-len(ys))
        left=Counter(xs);right=Counter(ys);out=set()
        xgroups=sorted(left)
        def allocate(k,remain,z):
            if k==len(xgroups):
                out.add(tuple(sorted(a for a in z if a)));return
            x=xgroups[k];count=left[x];types=tuple(remain)
            def options(a,more,chosen):
                if a==len(types):
                    if more:return
                    nxt=remain.copy();extra=[]
                    for y,n in chosen:
                        nxt[y]-=n
                        if not nxt[y]:del nxt[y]
                        extra.extend([x|y]*n)
                    allocate(k+1,nxt,z+extra);return
                y=types[a]
                for n in range(min(remain[y],more)+1):options(a+1,more-n,chosen+([(y,n)] if n else []))
            options(0,count,[])
        allocate(0,right,[]);blocks.append(tuple(out))
    return tuple(sorted({tuple(sorted(j for a in q for j in a)) for q in product(*blocks)}))
def run():
    fields_at=[sum(1<<j for j,x in enumerate(fields) if i in x) for i in range(4)]
    shapes={(d,i):local(d,i) for d in (14,15,16) for i in range(4)}
    print('point possibilities',{k:len(v) for k,v in shapes.items()},flush=True)
    outputs={}
    for ds in sorted(set(p for d in [(15,15,15,15),(14,15,15,16),(15,15,15,16)] for p in permutations(d))):
        if any(not shapes[d,i] for i,d in enumerate(ds)):continue
        # More overlap is shared by the two high triple-incidence sites 2 and 3.
        order=(2,3,0,1);cur={()};seen=0
        for i in order:
            cur={z for q in cur for opt in shapes[ds[i],i] for z in join(q,opt,seen,fields_at[i])};seen|=fields_at[i]
            if not cur:break
        good=[]
        for atom in cur:
            f=actual(atom)
            if all((a&b)!=(b&c) or (b&c)!=(a&c) for a,b,c in combinations(f,3)):good.append(atom)
        print(ds,'consistent',len(cur),'sunflower-free',len(good),flush=True);outputs[str(ds)]=sorted(good)
    (H/'dense_row_shapes.json').write_text(json.dumps(outputs,separators=(',',':'))+'\n')
if __name__=='__main__':run()
