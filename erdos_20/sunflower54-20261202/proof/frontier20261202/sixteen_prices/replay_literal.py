"""Replay an identified shard per support/degree stratum and check its distributed samples on eighteen physical sites."""
from pathlib import Path
import hashlib,json,subprocess,re
p=Path(__file__).resolve().parent
lit=p.parent/'literature'
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
sha=lambda b:hashlib.sha256(b).hexdigest()
info={}
for b in (13,14):
    for d in (9,10,11):
        folder=lit/f'global19_{b}_{d}'
        samples=[(f,json.loads(f.read_text())) for f in folder.glob('*.json')]
        samples=[(f,j) for f,j in samples if j['generated']>=6]
        f,j=min(samples,key=lambda item:(abs(item[1]['generated']-100),item[0].name))
        n=j['generated']; select={v*(n-1)//7 for v in range(8)}
        gen='/tmp/d2gen19-fast' if b==13 else '/tmp/d2gen14-global19' if d==10 else '/tmp/d2gen14-fast'
        assert sha(Path(gen).read_bytes())==j['generator_sha256']
        payload=subprocess.check_output([gen,catalogue,str(d),'19',str(d),'-1','all',str(f.with_suffix('.ids'))])
        assert sha(payload)==j['stream_sha256']
        rows=[l for l in payload.splitlines(keepends=True) if l.startswith(b'witness ')]
        assert len(rows)==n
        draw=b''.join(rows[i] for i in sorted(select))
        result=subprocess.check_output([p/'literal_shore'],input=draw).decode()
        record={'shard':str(f.relative_to(p.parent)),'shard_sha256':sha(f.read_bytes()),'reproduced_stream_sha256':sha(payload),'indices':sorted(select),'physical_input_sha256':sha(draw),'physical_check':result.splitlines()}
        info[f'{b}/{d}']=record
        print(b,d,n,record['physical_check'],flush=True)
(p/'literal_samples.json').write_text(json.dumps({'source_sha256':sha((p/'literal_shore.cpp').read_bytes()),'binary_sha256':sha((p/'literal_shore').read_bytes()),'samples':info},indent=2)+'\n')
