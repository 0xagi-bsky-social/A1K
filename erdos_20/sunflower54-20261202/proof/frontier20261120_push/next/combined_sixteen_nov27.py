"""Check sixteen-site root coverage, including one-row deletion at a marked root."""
from check_sixteen_nov27 import rows
from catalogue import P,physical
import sys


def closed(n,d,domain):
    paths=[P/f'universal_16_{n}_{d}_0_1.jsonl']
    if n==55:paths.extend(P/f'{direction}_16_55_{d}_nov27.jsonl' for direction in ('reverse','middle'))
    outcomes={}
    for file in paths:
        if not file.exists():continue
        data=rows(file)
        assert len(data)==len(set(i for i,_ in data)) and all(i in domain for i,_ in data)
        assert all(set(r)=={'threshold','alignments','pruned','leaves','colored','open'} and
                   all(type(v) is int and v>=0 for v in r.values()) for _,r in data)
        for i,r in data:
            result=r['open']==0
            assert i not in outcomes or outcomes[i]==result
            outcomes[i]=result
    if n==55 and d==14:
        for name,i in [('trace152_nov27.log',152),('capped_hard95_nov27.log',95),('every_hard95_nov27.log',95)]:
            file=P/name
            if not file.exists() or not file.stat().st_size:continue
            fields=file.read_text().splitlines()[-1].split()
            assert fields[:5]==['result','55','14',str(i),'-1'] and fields[15]=='open' and i in domain
            result=int(fields[16])==0
            assert i not in outcomes or outcomes[i]==result
            outcomes[i]=result
    return {i for i,excluded in outcomes.items() if excluded}


if __name__=='__main__':
    for d in range(14,21):
        req={i for i,f in enumerate(physical(d)) if max(f).bit_length()<16}
        at55=closed(55,d,req)
        at56=closed(56,d,req)
        if d==14:
            from maxroot_sweep import weight
            viable={i for i in req if weight(physical(d)[i])>=777}
            regular=[x for o in (0,1) for x in rows(P/f'maxroot_16_56_14_20_{o}_200_2.jsonl')]
            assert {i for i,r in regular if r['open']==0}==viable and len(regular)==len(viable)
            at56|=req
        joint=at56|at55
        if '--complete56' in sys.argv:assert joint==req,f'missing size-56 roots at degree {d}'
        if '--complete55' in sys.argv:assert at55==req,f'missing size-55 roots at degree {d}'
        if '--complete55-high' in sys.argv and d>=15:assert at55==req,f'missing size-55 roots at degree {d}'
        print(f'D{d} domain={len(req)} N55={len(at55)} N56_from_either_size={len(joint)}',
              'N56_missing='+','.join(map(str,sorted(req-joint))))
