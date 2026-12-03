"""Account for every canonical 12-triple system and every final candidate pool by sector."""
from pathlib import Path
import hashlib,json
d=Path(__file__).resolve().parent
def verify(k,engine="exact"):
    K=[tuple(map(int,l.split()[1:])) for l in (d.parents[1]/'frontier20261120_push/next/all_links.txt').open() if l.startswith(str(k)+' ')]
    summary=[]
    for v,m in ((17,14),(18,14),(17,15),(18,15),(18,16)):
        a=d/f'literal_{v}_{m}_{k}.out';b=d/f'{engine}_{v}_{m}_{k}.out'
        lines=[s.split() for s in a.read_text().splitlines()]
        assert [int(r[0]) for r in lines]==list(range(len(K)))
        assert all(r[1] in ('support','degree','capacity','color','reverse','retained') for r in lines)
        need={int(r[0]) for r in lines if r[1]=='retained'}
        rest=[list(map(int,l.split())) for l in b.read_text().splitlines()]
        assert len(rest)==len(need) and {r[0] for r in rest}==need and all(r[1]==0 for r in rest)
        summary.append(dict(sites=v,maximum=m,root_count=len(K),exact_pools=len(need),nodes=sum(r[2] for r in rest),prefilter_sha256=hashlib.sha256(a.read_bytes()).hexdigest(),exact_sha256=hashlib.sha256(b.read_bytes()).hexdigest()))
    return summary
if __name__=='__main__':
 import sys
 x=verify(int(sys.argv[1]) if len(sys.argv)>1 else 12,sys.argv[2] if len(sys.argv)>2 else "exact")
 print(json.dumps(x,indent=2))
