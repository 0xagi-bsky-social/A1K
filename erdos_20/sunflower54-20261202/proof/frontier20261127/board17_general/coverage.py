"""Validate complete root domains and report partial domains with exact denominators."""
from sweep import HERE,physical
import json,sys

def coverage(n,d):
    req={i for i,f in enumerate(physical(d)) if max(f).bit_length()<17}
    outcomes={}
    for f in HERE.glob(f'cases_{n}_{d}_*_*.jsonl'):
        found=list(map(json.loads,f.open()));assert len(found)==len({i for i,_ in found})
        for i,r in found:
            assert i in req and set(r)=={'threshold','alignments','pruned','leaves','colored','open'}
            assert all(type(e) is int and e>=0 for e in r.values())
            closed=not r['open'];assert i not in outcomes or outcomes[i]==closed;outcomes[i]=closed
    return req,{i for i,v in outcomes.items() if v}

if __name__=='__main__':
    checks=[tuple(map(int,s.split('/'))) for s in sys.argv[1:]]
    for n,d in checks:
        req,done=coverage(n,d);print(n,d,'required',len(req),'excluded',len(done),flush=True)
        assert req==done
