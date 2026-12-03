"""Exact trace pricing for paired 17--15 layouts left by the integer covers."""
from sweep import H,R,setup
from collections import Counter
import json,sys
sys.path.insert(0,str(R/'sixteen17'))
from independent import fileints,faces,by_n,allowed,maskbits,verify_prices
import efficient_prices as EP
def run(a,check=False):
    root=H/f'root_{a}';roles,domains=setup(a);ct=Counter()
    for i in sorted({i for z in domains.values() for i in z}):
        d=root/f'point_{i}';p=d/'tasks.txt'
        if not p.exists():continue
        for l in p.read_text().splitlines():
            tag,far,na,nb=l.split();q=d/tag;f=q/'strong_hard.txt'
            if not f.exists():continue
            rows=f.read_text().splitlines();cp=q/'priced.jsonl'
            if not rows:continue
            if not check and cp.exists() and len(cp.read_text().splitlines())==len(rows):continue
            old={(z["b"],z["j"],z["h"]):z for l in cp.read_text().splitlines() for z in [json.loads(l)]} if check else {}
            records=[]
            for l in rows:
                b,j,h,_=map(int,l.split());n,*v=map(int,(q/'boards').read_text().splitlines()[b].split());seed=fileints(q/'fixed');shared=fileints(q/'shared');k=len(shared)
                tail=faces(fileints(q/'near')[j],v[:int(na)])+faces(fileints(root/f'orient_{far}.txt')[h],v[int(na):]);fixed=tuple(y|1<<25 for y in seed)+tuple(y|3<<25 for y in shared)+tuple(y|1<<26 for y in tail);assert len(fixed)==32-k
                allT,valid,_=by_n(n)
                for t in tail:valid&=allowed(n,seed,t)
                assert not valid&1
                def upper(t):return 1 if t.bit_count()==4 else (15,6,2)[t.bit_count()-1]-sum(f&t==t for f in fixed)
                T=tuple(sorted(t for id0 in maskbits(valid) for t in [allT[id0]] if upper(t)>0));cap=tuple(upper(t) for t in T)
                if check:
                    z=old.pop((b,j,h));top=z["closed_at"];assert z["goal"]==55-len(fixed)
                    if top:
                        assert z["cost"]<(top-len(fixed))*z["den"]
                        verify_prices(fixed,T,cap,{**z,"goal":top-len(fixed)},top-len(fixed),degree=15,disjoint_witness=True)
                    ct[top]+=1;continue
                pool=EP.constraints(T,cap,fixed,n)
                for v0 in range(n):
                    cut=tuple(j0 for j0,t in enumerate(T) if t>>v0&1)
                    if cut:pool[cut]=min(pool.get(cut,15),15-sum(bool(t>>v0&1) for t in fixed))
                goal=55-len(fixed);ret=EP.fast17.cover(pool,cap,goal) or EP.fast17.tight.cert(T,cap,pool,goal);num,den,pr,_=ret
                z=dict(b=b,j=j,h=h,goal=goal,cost=num,den=den);top=55 if num<goal*den else 56 if num<(goal+1)*den else 0
                if top:z['prices']=pr;verify_prices(fixed,T,cap,{**z,'goal':top-len(fixed)},top-len(fixed),degree=15,disjoint_witness=True)
                z['closed_at']=top;records.append(z);ct[top]+=1
            if check:
                assert not old;continue
            tmp=q/'priced.pending';tmp.write_text(''.join(json.dumps(z,separators=(',',':'))+'\n' for z in records));tmp.replace(cp)
            print('priced',a,i,tag,len(rows),'cumulative',dict(ct),flush=True)
    if check:print('exact price replay',a,dict(ct),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),'--check' in sys.argv)
