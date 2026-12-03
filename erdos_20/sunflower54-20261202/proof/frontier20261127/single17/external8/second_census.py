"""Cross-check a disjoint intersecting-eight placement with a Python trace table independent of the C++ masks."""
from scan import H,BASE,charts,faces,vertices,bit,fileints,verify_prices
from independent import by_n,allowed,maskbits
from collections import Counter
import json,sys
def check(a,m):
    first=fileints(H.parent/f'first_{a}.txt');ors=fileints(BASE/f'orient_{m}.txt');boards=charts(first,7 if m=='q' else 6)
    zs={(s['b'],s['j']):s for line in (H/f'prices_{a}_{m}.jsonl').read_text().splitlines() for s in [json.loads(line)]}
    C=Counter()
    for b,(n,v) in enumerate(boards):
        allT,valid,_=by_n(n)
        for j,design in enumerate(ors):
            rows=faces(design,v);ok=valid
            for y in rows:ok&=allowed(n,first,y)
            if ok&1:assert all(x&y for x in first for y in rows);C['forced clique']+=1;continue
            T=[];cap=[]
            for z in maskbits(ok):
                t=allT[z];k=t.bit_count();c=1 if k==4 else (15,6,2)[k-1]-sum(f&t==t for f in first+rows)
                if c>0:T.append(t);cap.append(c)
            if sum(cap)<23:continue
            if all(x&y for x in T for y in rows):C['eight transversal']+=1;continue
            p=zs.pop((b,j));fixed=tuple(x|1<<25 for x in first)+tuple(y|1<<26 for y in rows)
            if p['kind']=='open':C['open']+=1;continue
            sorted_coords=sorted(zip(T,cap));verify_prices(fixed,[v for v,c in sorted_coords],[c for v,c in sorted_coords],p,23,degree=15,disjoint_witness=True);C['integer prices']+=1
    assert not zs;C.update(boards=len(boards),placements=len(boards)*len(ors))
    import ast
    primary=[line for line in (H/'scan.log').read_text().splitlines() if line.startswith(f'{a} {m} ')]
    assert len(primary)==1 and dict(C)==ast.literal_eval(primary[0].split(' ',2)[-1])
    print(a,m,dict(C),flush=True)
if __name__=='__main__':
    for a in map(int,sys.argv[1:]):
        for m in ('8a','8b','q'):check(a,m)
