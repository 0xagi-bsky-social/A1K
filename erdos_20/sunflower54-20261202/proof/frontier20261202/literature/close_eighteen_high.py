"""Reconstruct the full high-neighborhood chain from roots through site maps and rational covers."""
from pathlib import Path
import hashlib,json,sys
from board_dual_replay import verify
from board_price import compress
p=Path(__file__).resolve().parent
cat=p.parents[1]/'frontier20261120_push/next/all_links.txt'
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
out={}
for d in (13,14,15,16):
    repfile=p/f'eighteen_broad_classes{d}.json'
    cls=json.loads(repfile.read_text());reps=cls['representatives'];maps=cls['maps']
    by_key={(s,seq,root):(rep,perm) for s,seq,root,rep,perm in maps}
    assert len(by_key)==len(maps)
    allroots={13:[],14:[]};counter=0
    for line in cat.open():
        sf,*K=map(int,line.split())
        if sf!=d:continue
        for board in allroots:
            if max(K).bit_length()<board:allroots[board].append(counter)
        counter+=1
    observed=set();sectors={}
    for s in (13,14):
        ids=p/f'eighteen{s}_broad_ids{d}.txt';log=p/f'eighteen{s}_m16_d{d}.out';hist=p/f'eighteen{s}_m16_d{d}.json'
        r=json.loads(hist.read_text());assert list(map(int,ids.read_text().split()))==allroots[s]
        assert r['roots']==len(allroots[s]) and r['exact_support']==(s==14)
        lines=log.read_text().splitlines();footer=lines[-1].split()
        assert r['open']==int(footer[5]) and r['marked']==int(footer[1])==int(footer[3])+int(footer[5])and footer[-1]=='1'
        for l in lines:
            if not l.startswith('open '):continue
            _,seq,root,*strH=l.split();key=(s,int(seq),int(root));assert key not in observed;observed.add(key)
            H,n=compress(list(map(int,strH)));j,perm=by_key[key];assert sorted(perm)==list(range(n))
            assert sorted(sum(1<<perm[v] for v in range(n) if a>>v&1) for a in H)==sorted(reps[j])
        sectors[s]=dict(r,output_sha256=sha(log),ids_sha256=sha(ids))
    assert observed==set(by_key)
    cert=p/f'eighteen_broad_fast{d}.jsonl'
    cases=[] if not reps else [json.loads(line)for line in cert.read_text().splitlines()]
    assert len(cases)==len(reps)
    caps=[]
    for i,(r,H) in enumerate(zip(cases,reps)):
        assert r['root']==i and r['H']==H and r['required']==36
        u=verify(r,18,16,19);caps.append(u);assert u<=35,(d,i,u)
    out[d]=dict(sectors=sectors,mapped=len(maps),representatives=len(reps),maximum_exterior_cap=max(caps)if caps else None,representative_sha256=sha(repfile),dual_sha256=sha(cert)if cases else None)
    print(d,'generation and prices validated',len(maps),'mapped',len(reps),'classes',max(caps)if caps else '-',flush=True)
(p/'eighteen_high_complete.json').write_text(json.dumps(out,indent=2)+'\n')
