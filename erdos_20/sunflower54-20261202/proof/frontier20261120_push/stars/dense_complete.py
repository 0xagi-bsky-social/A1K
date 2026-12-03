"""Bound 57-completions of the complete nineteen-row overlap neighborhood."""
from dense_row import *
sys.path.insert(0,str(H.parent/'dense'))
from face import rowcuts,append_cuts,opt
from extension import bits
from math import comb
import ast
def target_shapes():
    data=json.loads((H/'dense_row_shapes.json').read_text());out=[]
    for ds,shapes in sorted(data.items()):
        d=ast.literal_eval(ds)
        for sh in shapes:out.append((d,tuple(sh)))
    return out
def bound(ds,shape,more=(),cert=None):
    return bound_rows(ds,actual(shape)+more,19,cert)
def bound_rows(ds,f,overlap_cap,cert=None,lower=(),return_model=False,ambient=18):
    if not all((a&b)!=(a&c) or (a&c)!=(b&c) for a,b,c in combinations(f,3)):return -999,None
    s=max(f).bit_length();tail=ambient-s
    if tail<0:return -999,None
    R=[];cap=[];fg=[(a,b,a&b) for a,b in combinations(f,2)]
    for k in range(5):
        if 4-k>tail:continue
        for z in combinations(range(s),k):
            t=sum(1<<i for i in z)
            if (t&15).bit_count()>1 or t in f or any(t&a==u==t&b for a,b,u in fg):continue
            R.append(t);cap.append(min(comb(tail,4-k),(20,16,6,2,1)[k]))
    eq={}
    def add(ids,upper,sgn=1):
        r=tuple((i,sgn) for i in ids)
        if r or upper<0:eq[r]=min(eq.get(r,upper),upper)
    for p in range(s):
        ix=[i for i,t in enumerate(R) if t>>p&1];u=sum(bool(r>>p&1) for r in f)
        upper=ds[p] if p<4 else (15 if 16 in ds else 16)
        add(ix,upper-u);add(ix,u-(ds[p] if p<4 else 6),-1)
    for k in (2,3):
        for q in combinations(range(s),k):
            key=sum(1<<i for i in q);u=sum((y&key)==key for y in f);add([i for i,x in enumerate(R) if (x&key)==key],(6 if k==2 else 2)-u)
    for r in f:
        buckets=defaultdict(list)
        for i,x in enumerate(R):buckets[r&x].append(i)
        counts=Counter(x&r for x in f if x!=r)
        for t in buckets.keys()|counts.keys()|{0}:
            add(buckets[t],(20,8,3,1)[t.bit_count()]-counts[t])
        add(buckets[0],counts[0]-13,-1)
        add([i for i,t in enumerate(R) if (t&r).bit_count()>=2],overlap_cap-sum((x&r).bit_count()>=2 for x in f))
    for r,limit in lower:
        near=[i for i,t in enumerate(R) if (t&r).bit_count()>=2]
        add(near,sum((x&r).bit_count()>=2 for x in f)-limit,-1)
    total=list(eq.items())
    rowcuts(f,R,total,ds.index(16) if 16 in ds else None);append_cuts(total,f,R,f)
    if return_model:return R,total,cap,57-len(f)
    val,proof,_=opt(R,total,cap,cert)
    return val+len(f),proof
def large(f):
    from eleven_ambient import all_cliques
    adj=[sum(1<<j for j,t in enumerate(f) if j!=i and (r&t).bit_count()>=2) for i,r in enumerate(f)]
    return max(m.bit_count() for m in all_cliques(adj))
def run(read):
    shapes=target_shapes();path=H/'dense_price.json';store=json.loads(path.read_text()) if read else []
    live=[]
    for j,(ds,sh) in enumerate(shapes):
        if large(actual(sh))>=10:out=[j,'dense ten']
        else:
            val,cert=bound(ds,sh,cert=store[j][1] if read else None);out=[j,cert,val]
            if val>=57:live.append((j,ds,val))
        if read:assert store[j]==out
        else:store.append(out)
    if not read:path.write_text(json.dumps(store,separators=(',',':'))+'\n')
    print(len(shapes),'profiles on',len(set(sh for ds,sh in shapes)),'distinct labeled neighborhoods, open',len(live),live,flush=True)
if __name__=='__main__':run(sys.argv[1]=='check')
