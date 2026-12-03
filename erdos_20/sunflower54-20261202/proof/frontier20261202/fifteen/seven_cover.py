"""Prove a disjunction of marked pairs without materializing a Cartesian product of star components."""
import inspect,json,sys
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import lru_cache
import seven_high_pairs as high
from six_reciprocal_roles import rs,here
known={78,84,462,469,515,519,747,798,818,824,1018,2347}
colors=1
raw=inspect.getsource(rs.run)
raw=raw.replace('        if h==59 and sum(U[i]', '        if small==7 and sum(U[i] for i in q if D[i]!=small)+2*g>59:continue\n        if h==59 and sum(U[i]')
start=raw.index('    from functools import lru_cache');end=raw.index('    live=[]',start)
raw=raw[:start]+'''    from itertools import combinations
    prefixes=set()
    for degree,word in donors:
        for i in range(1,len(word)+1):
            for subset in combinations(word,i):prefixes.add((degree,len(word),subset))
    def starts(degree,c,slots):return (degree,c,slots) in prefixes
'''+raw[end:]
raw=raw.replace('        multiplicity=Counter', '        if idx not in known:continue\n        multiplicity=Counter')
start=raw.index('        rawgood.append(idx)');end=raw.index("    print('members'",start)
raw=raw[:start]+'''        process(idx,K,tables,multiplicity,starts)
    print('source catalogue',len(shapes),'admitted seven links',len(known),'whole-row inputs',nrows,flush=True)
'''

def process(index,K,tables,mult,starts):
    neighbors=[(y,z)for y,z in combinations(sorted(mult),2) if any(e&y and e&z for e in K)]
    component=[];unused=set(range(7))
    while unused:
        ids={unused.pop()}
        while True:
            new={j for j in unused if any(K[j]&K[i] for i in ids)}
            if not new:break
            ids|=new;unused-=new
        component.append(tuple(sorted(ids)))
    choices=sorted(component,key=lambda g:(len(g),sum(len(tables[i])for i in g)))
    if len(choices)>1:choices.append(tuple(range(7)))
    for rowset in choices:
        stats=Counter();kept=set();exact=Counter()
        @lru_cache(maxsize=128)
        def solve(remaining,state):
            stats['nodes']+=1
            word=dict(state)
            candidate=[]
            for y,z in neighbors:
                if y not in word or z not in word:continue
                d,py=word[y];e,pz=word[z]
                if (d,e)!=(15,15) or len(py)!=mult[y] or len(pz)!=mult[z]:continue
                cost=len(high.roles[py])*len(high.roles[pz])
                candidate.append((cost,y,z,py,pz))
            if candidate:
                options=[]
                for _,y,z,py,pz in sorted(candidate)[:4]:
                    bins=high.pair(index,y.bit_length()-1,z.bit_length()-1,py,pz);options.append(bins)
                    if not bins:break
                best=min(options,key=lambda v:(len(v-kept),len(v),sorted(v)))
                # Early terminal only for a small literal disjunction. At an exhaustive
                # leaf, retain a larger disjunction if that is the only one established.
                if len(best)<=20 or not remaining:
                    kept.update(best);stats['covered']+=1;exact[len(best)]+=1;return True
            if not remaining:
                stats['uncovered']+=1;return False
            best=None
            for j in remaining:
                options=[]
                for pat in tables[j]:
                    new=[]
                    for v,t,c in pat:
                        d=rs.D[t]
                        if v in word:
                            old,ports=word[v]
                            if old!=d:break
                        else:ports=()
                        extended=tuple(sorted((*ports,(t,c))))
                        if not starts(d,mult[v],extended):break
                        new.append((v,(d,extended)))
                    else:options.append(new)
                if not options:stats['impossible']+=1;return True
                if best is None or len(options)<len(best[1]):best=(j,options)
            j,options=best;nxt=tuple(t for t in remaining if t!=j)
            for upd in options:
                temp=word.copy();temp.update(upd)
                if not solve(nxt,tuple(sorted(temp.items()))):return False
            return True
        ok=solve(rowset,())
        print('source',index,'row subset',rowset,'covered',ok,'selected',len(kept),'stats',dict(stats),'sizes',dict(exact),flush=True)
        solve.cache_clear()
        if ok:
            (here/f'seven_cover_{index}.txt').write_text(''.join(f'{a} {x} {b} {z}\n'for ((a,x),(b,z))in sorted(kept)))
            return
    print('gap at seven link',index,flush=True)

if __name__=='__main__':
    if len(sys.argv)>1:known.intersection_update(map(int,sys.argv[1:]))
    space=dict(rs.__dict__,known=known,process=process);exec(raw,space)
    space['run'](55,15,7,60,1)
