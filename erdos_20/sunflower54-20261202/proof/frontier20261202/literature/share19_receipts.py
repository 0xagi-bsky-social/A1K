"""Expose completed accelerated shards to the original sequential workers so certified work is skipped."""
from pathlib import Path
import hashlib,json,os
p=Path(__file__).resolve().parent
for d,src_suffix,dst_suffix in [(d,s,t) for d in (9,10) for s,t in [('_end','_tail'),('_tail','')]]:
    target=p/f'nineteen13_m14_d{d}{dst_suffix}';source=p/f'nineteen13_m14_d{d}{src_suffix}'
    links=0
    for rec in source.glob('*.json'):
        r=json.loads(rec.read_text());out=rec.with_suffix('.out');ids=rec.with_suffix('.ids')
        assert hashlib.sha256(out.read_bytes()).hexdigest()==r['output_sha256']
        assert set(map(int,ids.read_text().split()))==set(r['roots'])
        if any((target/x.name).exists() for x in (ids,out,rec)):continue
        try:
            for x in (ids,out,rec):os.link(x,target/x.name)
            links+=1
        except FileExistsError:pass
    print('degree',d,'shared terminal shards',links)
