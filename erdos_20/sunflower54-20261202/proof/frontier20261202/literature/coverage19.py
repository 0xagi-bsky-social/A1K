"""Reconcile all distinct physical roots in the seventeen-site maximum-fourteen nineteen-neighbor search."""
import hashlib,json,re,sys
from pathlib import Path
p=Path(__file__).resolve().parent
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
out={}
for d in (8,9,10,11):
    allowed=set(map(int,(p/f'nineteen13_ids{d}.txt').read_text().split()))
    if d==8:
        generation=p/'nineteen13_gen8.log'; price=p/'nineteen13_m14_price8.log'; loosen=p/'nineteen13_m16_price8.log'
        a=generation.read_text().splitlines()[-1].split();b=price.read_text().splitlines()[-1].split()
        assert a[0]=='degree' and int(a[3])==len(allowed) and a[-1]==b[1]==b[3] and b[5:] == ['0','finished_input','1']
        assert loosen.read_text().splitlines()[-1]==price.read_text().splitlines()[-1]
        out[d]=dict(domain=len(allowed),covered=len(allowed),open=0,nodes=int(a[-3]),completions=int(a[-1]),
                    generation_sha256=sha(generation),price_sha256=sha(price),broad_price_sha256=sha(loosen))
        continue
    visited={};commit=hashlib.sha256();nodes=records=opens=0
    if d==10:visited[1]='analytic'
    for dirname in (f'nineteen13_m14_d{d}', f'nineteen13_m14_d{d}_tail',f'nineteen13_m14_d{d}_end'):
        folder=p/dirname
        for file in sorted(folder.glob('*.json')):
            r=json.loads(file.read_text());ids=list(map(int,file.with_suffix('.ids').read_text().split()))
            assert ids==r['roots']==sorted(set(ids)) and set(ids)<=allowed
            raw=file.with_suffix('.out');assert sha(raw)==r['output_sha256']
            lines=raw.read_text().splitlines()
            m=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',lines[-1])
            assert m and int(m[1])==int(m[2])+int(m[3])==r['generated'] and int(m[3])==r['open']
            assert sum(l.startswith('open ') for l in lines)==r['open']
            if any(i in visited for i in ids):
                assert all(visited[i]==r['stream_sha256'] for i in ids)
                continue
            for i in ids:visited[i]=r['stream_sha256']
            nodes+=r['nodes'];records+=r['generated'];opens+=r['open']
            commit.update((str(file.relative_to(p))+' '+sha(file)+'\n').encode())
    out[d]=dict(domain=len(allowed),covered=len(visited),open=opens,nodes=nodes,completions=records,commitment=commit.hexdigest())
print(json.dumps(out),flush=True)
if '--commit' in sys.argv:
    assert all(r['domain']==r['covered'] and r['open']==0 for r in out.values())
    source=p.parents[1]/'frontier20261120_push/next/all_links.txt'
    generated={d:[]for d in out};serial={d:0 for d in out}
    for line in source.open():
        d,*K=map(int,line.split())
        if d not in generated:continue
        if max(K).bit_length()<=12:generated[d].append(serial[d])
        serial[d]+=1
    for d,ids in generated.items():assert ids==list(map(int,(p/f'nineteen13_ids{d}.txt').read_text().split()))
    assert 'classes 11529 weight minimum 270 unique minimizer' in (p/'ten_dominance19.log').read_text()
    binaries={name:sha(Path('/tmp')/name)for name in ('d2gen13','d2gen13n19','d2gen19-fast','d2-price-nineteen')}
    for d in (9,10,11):
        accepted={binaries['d2gen19-fast'],binaries['d2gen13n19' if d==10 else 'd2gen13']}
        for path in p.glob(f'nineteen13_m14_d{d}*/*.json'):
            rec=json.loads(path.read_text())
            assert rec['generator_sha256'] in accepted and rec['price_sha256']==binaries['d2-price-nineteen']
    files=['coverage19.py','shore20_independent.cpp','build_nineteen13.py','build_nineteen_fast.py','price_nineteen.cpp','nineteen_shards.py','check_partial_p10.py','ten_dominance19.py','check_partial_p10.log','ten_dominance19.log']
    result={'degrees':out,'catalogue_sha256':sha(source),'sources':{name:sha(p/name)for name in files},'executed_binaries':binaries}
    (p/'nineteen13_complete.json').write_text(json.dumps(result,indent=2)+'\n')
