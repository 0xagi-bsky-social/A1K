"""Produce verified site bijections from each high-shore residual row list to its concrete representative."""
from collections import defaultdict
import json,sys
from pathlib import Path
from board_price import compress
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parents[1]/'frontier20261120_push/n56_shores'))
from shore_isomorphism import iso
for d in (13,14,15,16):
    classes=defaultdict(list);mapped=[];reps=[]
    for s in (13,14):
        for line in (p/f'eighteen{s}_m16_d{d}.out').read_text().splitlines():
            if not line.startswith('open '):continue
            _,seq,r,*rows=line.split();H,n=compress(list(map(int,rows)))
            ds=[sum(a>>i&1 for a in H)for i in range(n)]
            key=tuple(sorted(tuple(sorted(ds[i] for i in range(n)if a>>i&1)) for a in H))
            for j in classes[key]:
                perm=iso(H,reps[j])
                if perm is not None:break
            else:
                j=len(reps);reps.append(H);classes[key].append(j);perm=list(range(n))
            assert sorted(sum(1<<perm[i] for i in range(n) if a>>i&1) for a in H)==sorted(reps[j])
            mapped.append((s,int(seq),int(r),j,perm))
    (p/f'eighteen_broad_classes{d}.json').write_text(json.dumps({'maps':mapped,'representatives':reps})+'\n')
    with (p/f'eighteen_broad_reps{d}.txt').open('w') as out:
        for j,H in enumerate(reps):print('open',j,j,*H,file=out)
    print(d,'records',len(mapped),'unmarked',len(reps),flush=True)
