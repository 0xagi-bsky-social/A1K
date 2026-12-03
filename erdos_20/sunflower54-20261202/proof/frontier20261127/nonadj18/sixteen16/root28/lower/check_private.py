"""Independently reconstruct private designations, labeled placement coverage and the final prices."""
from domains_low import H,TOP,MAIN,BASE,pairs,install,module,independent,physical,autos,vertices,selected,graph
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,sys,time
from independent import allowed,by_n,maskbits,verify_prices
import efficient_prices as EP
def ppairs(common):
    # Recover connected components as literal site sets, independently of the generator's edge pairs.
    pending=set(common);valid=[]
    while pending:
        z=pending.pop();todo=z;pieces={z}
        while True:
            meet={e for e in pending if e&todo}
            if not meet:break
            for e in meet:todo|=e
            pending-=meet;pieces|=meet
        if len(pieces)!=2 or todo.bit_count()!=3:continue
        degrees={v:sum(e>>v&1 for e in pieces) for v in vertices((todo,))}
        valid.append(sum(1<<v for v,k in degrees.items() if k==1))
    return sorted(valid)
def run(ds,dt):
    base,roles=install(ds,dt); byid={int(r[0]):r for r in roles};Dmax=16 if ds==16 else 20
    test=module(independent,ds)
    for a in sorted({aa for aa,b in pairs[ds,dt]}):
        p=base/f'point_{a}';d=base/f'partial_{a}';che=d/'checked.log';lst=d/'tasks.txt'
        while not lst.exists() or not che.exists() or len(che.read_text().splitlines())!=len(lst.read_text().splitlines()):time.sleep(2)
        validjobs={s.split()[0] for s in lst.read_text().splitlines()};checks={r[0]:{r[i]:int(r[i+1]) for i in range(1,len(r),2)} for l in che.read_text().splitlines() for r in [l.split()]};assert set(checks)==validjobs
        source=tuple(sorted(physical(ds)[a]));sites=test.points(source);G=autos(source);test.group_check(G,source);cache={};ct=Counter();seen=set()
        manifest={};families={b for aa,b in pairs[ds,dt] if aa==a}
        for b in families:
            target=tuple(sorted(physical(dt)[b]))
            set1={graph(source,v) for v in sites if selected(graph(source,v))}
            set2={graph(target,v) for v in vertices(target) if selected(graph(target,v))}
            manifest[b]=set1&set2
        sigs={b:set() for b in families}
        certs=d/'rational.jsonl'
        with certs.open('w') as fp:
            for line in (p/'tasks.txt').read_text().splitlines():
                tag,far,na,nb=line.split();na=int(na);nb=int(nb);v,role=map(int,tag.split('_'));rid,b,name,vr,_,_=byid[role];sigs[b].add(graph(source,v))
                rawlink=tuple(e^(1<<v) for e in source if e>>v&1);w=test.points(rawlink);free=sorted(set(sites)-set(w)-{v});mp={x:i for i,x in enumerate(w+free)}
                comm=tuple(sorted(test.shift(e,mp) for e in rawlink));fixed=tuple(sorted(test.shift(e,mp) for e in source if not e>>v&1));near=test.near_shapes(name,vr,comm)
                assert near==test.fileints(p/tag/'near');fars=test.fileints(base/f'orient_{far}.txt');assert fixed==test.fileints(p/tag/'fixed') and comm==test.fileints(p/tag/'shared')
                gg=tuple(set(tuple(free.index(g[x]) for x in free) for g in G if g[v]==v and all(g[x]==x for x in w)))
                key=v,na,nb
                if key not in cache:cache[key]=test.generic_weights(p/tag/'boards',len(w)+len(free),[gg],[range(len(free))],len(w),na-len(w),nb)
                boards=cache[key]
                for leaves in ppairs(comm):
                    if any(r&leaves for r in fixed):continue
                    use=tuple(x for x in near if all(not e&leaves for e in test.faces(x,tuple(range(na)))))
                    if not use:continue
                    name2=f'{tag}_{leaves}';seen.add(name2);x=d/name2;assert name2 in checks and test.fileints(x/'near')==use
                    z=checks[name2];st=(x/'results.log').read_text().splitlines()[-1].split()
                    assert len(boards)==z['boards'] and len(boards)*len(use)*len(fars)==z['layouts']
                    assert z['initial_upper']==int(st[15]) and z.get('forced_intersecting',0)==int(st[13]) and z['open_reconstructed']==int(st[17])==z['integer_covers']+z['rational_rows']
                    hard=[tuple(map(int,l.split())) for l in (x/'strong_hard.txt').read_text().splitlines()];assert len(hard)==z['rational_rows']
                    ct['roles']+=1;ct['layouts']+=z['layouts'];ct['integer']+=z['integer_covers']
                    for bi,j,k,upper in hard:
                        n,X,Y=boards[bi];assert n<25
                        qq=tuple(test.faces(use[j],X)+test.faces(fars[k],Y));ts,active,_=by_n(n)
                        for e in qq:active&=allowed(n,fixed,e)
                        assert not active&1
                        R=[r|1<<25 for r in fixed]+[r|1<<26 for r in qq]+[r|3<<25 for r in comm];assert all(sum(r>>v&1 for r in R)==1 for v in vertices((leaves,)))
                        def cap(t,maxD):
                            return 1 if t.bit_count()==4 else max(0,{1:maxD,2:6,3:2}[t.bit_count()]-sum(r&t==t for r in R))
                        good=[ts[i] for i in maskbits(active) if not ts[i]&leaves];assert upper==len(R)+sum(cap(t,20) for t in good)
                        T=tuple(sorted(t for t in good if cap(t,Dmax)));c=tuple(cap(t,Dmax) for t in T);goal=55-len(R)
                        orig=EP.constraints
                        if Dmax==16:pool=orig(T,c,tuple(R),n)
                        else:
                            # Reprice all singleton incidence cuts with degree-20 capacities.
                            import inspect
                            src=inspect.getsource(orig).replace('1:16,2:6','1:20,2:6');env=dict(EP.__dict__);exec(src,env);pool=env['constraints'](T,c,tuple(R),n)
                        cost,den,proof,_=EP.fast17.cover(pool,c,goal) or EP.fast17.tight.cert(T,c,pool,goal)
                        obj={'case':[a,b,name2,bi,j,k],'cost':cost,'den':den,'goal':goal}
                        if cost<goal*den:
                            obj['prices']=proof;verify_prices(R,T,c,obj,goal,degree=Dmax,disjoint_witness=True);ct['rational']+=1
                        else:ct['unresolved']+=1;ct[f'unresolved_type_{b}']+=1
                        print(json.dumps(obj,separators=(',',':')),file=fp)
        assert seen==validjobs and sigs==manifest
        print(ds,dt,a,dict(ct),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
