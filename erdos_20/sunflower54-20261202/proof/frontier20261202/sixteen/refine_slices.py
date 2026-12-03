"""Compile certified physical exterior-row bounds, replaying every bijection used."""
import hashlib,json
from pathlib import Path
from coverage import here,digest

def make(i):
    root=list(map(int,(here/f'group_{i}.txt').open().readline().split()))
    base={s:[k,u] for s,k,u in (map(int,l.split()) for l in (here/f'mate_bound_{i}.txt').open())}
    receipts={}
    for k in (8,9,10):
        sp=here/f'shapes{k}.txt';positions=here/f'pointslices{k}.txt'
        if not sp.exists() or not positions.exists():continue
        shapes=[tuple(map(int,l.split()[1:])) for l in sp.open()]
        live=set()
        for j in range(len(shapes)):
            r=here/f'slices{k}_{j}.json'
            if not r.exists():continue
            data=json.loads(r.read_text());assert data['degree']==k and data['shape_id']==j
            assert data['source'][str(sp)]==digest(sp).hex() and data['source'][str(here/f'slice_id_{j}.txt')]==digest(here/f'slice_id_{j}.txt').hex()
            assert data['generator'].startswith(f'degree {k} roots 1 ') and data['general_price'].endswith('finished_input 1')
            if data['row_price'].endswith(' open 0 finished_input 1'):
                live.add(j);receipts[str(r)]=digest(r).hex()
        for l in positions.open():
            v,s,j,n,*seq=map(int,l.split())
            if v!=i or j not in live:continue
            H=list(t for t in root if not t&s);assert len(H)==k==base[s][0]
            sites={u for t in H for u in range(17) if t>>u&1};assert n==len(sites)==len(seq) and set(seq)==sites
            assert tuple(sorted(sum(1<<idx for idx,x in enumerate(seq) if t>>x&1) for t in H))==shapes[j]
            base[s][1]=min(base[s][1],19)
    for s,(k,u) in base.items():
        if k>=11:base[s][1]=min(u,19)
    local=here/f'row_bound_{i}.txt'
    if local.exists():
        for l in local.open():
            s,k,u=map(int,l.split());assert k==base[s][0];base[s][1]=min(base[s][1],u)
        receipts[str(local)]=digest(local).hex()
    text=''.join(f'{s} {k} {u}\n' for s,(k,u) in sorted(base.items()))
    stamp=hashlib.sha256(text.encode()).hexdigest()[:16]
    path=here/f'refined_{i}_{stamp}.txt';path.write_text(text)
    (here/f'proof_refined_{i}_{stamp}.json').write_text(json.dumps(receipts,indent=2)+'\n')
    return path
