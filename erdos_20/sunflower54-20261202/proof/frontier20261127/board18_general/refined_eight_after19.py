"""Every row at a marked low site must be feasible in the full family and every incident-row deletion."""
import ast,sys,json
from pathlib import Path
from functools import lru_cache
from itertools import permutations
from collections import defaultdict,Counter
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'low4'))
from updated_domain import bits,labels,old,T,d,rep,singleton,build
from corner_support import score
out=Path(__file__).resolve().parent;here=out.parent/'low4'
low_shift=int(sys.argv[2]) if len(sys.argv)>2 else None
index={tuple(t):i for i,t in enumerate(T.tolist())}
def source(n,m,small):
    _,raw=build(n,m,8,0,18,55,True)
    assert m==15
    raw=raw[((d[raw]==small).any(1))&(np.partition(d[raw],1,axis=1)[:,:2].sum(1)>=(19 if n==55 else 20))]
    if low_shift:
        degrees=d[raw];singles=singleton[raw];g=n+1-score[raw].sum(1)//6
        h=2*g[:,None]+singles.sum(1)[:,None]-singles
        raw=raw[np.all((degrees>n-low_shift)|(h<=59),axis=1)]
    by=defaultdict(set)
    for r in raw:
        for i in range(4):
            if d[r[i]]==small:
                by[int(r[i])].update(permutations(map(int,np.delete(r,i))))
    @lru_cache(None)
    def query(tags):
        i=index[(small,*sorted(tags))];out=set()
        for t in by[i]:
            total=(int(rep[i])+sum(int(rep[j]) for j in t))//3
            if all(total-int(rep[j])==v//4 and 4*(total-int(rep[i]))+v%4 in T[j,1:] for j,v in zip(t,tags)):
                out.add(tuple(int(d[j]) for j in t))
        return out
    print('source',n,m,small,'rows',len(raw),flush=True)
    return query

def run(m):
    base=source(56,m,8);lo15=source(55,15,7)
    lo16=source(55,16,7) if m==16 else None
    L7={};eight=[]
    for l in (old/'all_links.txt').open():
        k,*K=map(int,l.split())
        if k==8:eight.append(K)
    for j in (15,16):
        f=here/f'h60_order55_max{j}_seven.log'
        s=f.read_text()
        if 'projected survivors ' in s:L7[j]=set(ast.literal_eval(s.split('projected survivors ')[-1]))
    assert 15 in L7
    if m==16:assert 16 in L7
    decks=[list(map(int,l.split()))[1:] for l in (here/'eight_cards.txt').open()]
    output={}
    for idx,K in enumerate(eight):
        if idx not in (587,1602,6940):continue
        all_ok=L7[15] if m==15 else (L7[15]|L7[16])
        if not set(decks[idx])<=all_ok:continue
        full=set(v for e in K for v in bits(e))
        results=[]
        pasch=[]
        unseen=set(K)
        while unseen:
            comp={unseen.pop()}
            while True:
                support=set.union(*(set(bits(f)) for f in comp))
                touch={e for e in unseen if any(x&e for x in support)}
                if not touch:break
                comp|=touch;unseen-=touch
            if len(comp)==4 and len(support)==6 and all(sum(bool(x&e) for e in comp)==2 for x in support) and all((e&f).bit_count()==1 for e in comp for f in comp if e!=f):
                pasch.append(support)
        spreads=Counter()
        for peak in ([0] if m==15 else [0,*sorted(full)]):
            if m==16 and any(decks[idx][j] not in L7[15 if peak&e else 16] for j,e in enumerate(K)):continue
            constraints=[]
            for i,e in enumerate(K):
                vs=list(bits(e));tags=tuple(labels(K,e)[q] for q in vs)
                allowed={a for a in base(tags) if all((j==16)==(m==16 and q==peak) for j,q in zip(a,vs))}
                allowed={a for a in allowed if all(v+8>=20 and (v+8>=21 or sum(bool(q&row)for row in K)==1)for v,q in zip(a,vs))}
                for j,f in enumerate(K):
                    if i==j:continue
                    sub=K[:j]+K[j+1:];tags=tuple(labels(sub,e)[q] for q in vs)
                    cell=lo15(tags) if m==15 or peak&f else lo16(tags)
                    allowed={a for a in allowed if tuple(v-int(bool(q&f)) for v,q in zip(a,vs)) in cell}
                constraints.append((vs,allowed))
            if not all(a for vs,a in constraints):continue
            found=Counter()
            def assign(todo,word):
                if not todo:
                    h=sum(v==15 for v in word.values());used=len(word)+1
                    total=sum(word.values())+8
                    rest=18-used
                    # The unique maximum lies outside this displayed star if peak=0 at m=16.
                    unseen=int(m==16 and not peak)
                    if rest<unseen or not(total+16*unseen+8*(rest-unseen)<=224<=total+16*unseen+15*(rest-unseen)):return
                    if m==15 and any(sum(word[x]==15 for x in comp)<2 for comp in pasch):return
                    hist=tuple(sum(v==j for v in word.values()) for j in range(8,17))
                    spreads[peak,hist]+=1
                    found[h]+=1
                    return
                domains=[]
                for k in todo:
                    vs,pat=constraints[k]
                    opts=[a for a in pat if all(word.get(q,v)==v for q,v in zip(vs,a))]
                    if not opts:return
                    domains.append((len(opts),k,opts))
                _,k,opts=min(domains,key=lambda obj:obj[0])
                for a in opts:assign(todo-{k},{**word,**dict(zip(constraints[k][0],a))})
            assign(set(range(8)),{})
            if found:results.append((peak,dict(sorted(found.items()))))
        output[idx]=[[peak,hist,n] for (peak,hist),n in sorted(spreads.items())]
        suffix=f'_low{low_shift}' if low_shift else ''
        (out/f'refined_eight_after19{suffix}.json').write_text(json.dumps(output)+'\n')
        print('root',idx,'hereditary colorings by 16-neighbor and number of 15-neighbors',results,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
