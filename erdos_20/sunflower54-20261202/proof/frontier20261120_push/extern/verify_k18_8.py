"""Rebuild the ten-site K18,8 subcase and replay all rational terminal prices."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
from itertools import combinations
from er_price import system,sf,replay
P=Path(__file__).resolve().parent
base=P.parents[1]/'frontier20261107/research/target56'
models=base/'low_moments/independent_models.txt'
seven='--seven' in sys.argv
tag='e7' if seven else 'er'
reserve=7 if seven else 8
cases=[('single',(3,68),models),('fiber',(0,686,'fiber'),P/'fibers18.txt'),('double',(0,1483,'double'),P/'double10.txt')]
with TemporaryDirectory() as cwd:
    cache=Path(cwd);canon=cache/'canon';solver=cache/'solver'
    run(['g++','-O2','-std=c++20',str(P/'canonical_eighteen.cpp'),'-o',str(canon)],check=True)
    if '--run' in sys.argv:
        run(['g++','-O2','-std=c++20',str(P/('eighteen_seven.cpp' if seven else 'eighteen_red.cpp')),'-o',str(solver)],check=True)
        assert run([sys.executable,str(P/'fibers18.py')],text=True,capture_output=True,check=True).stdout==(P/'fibers18.txt').read_text()
        assert run([sys.executable,str(P/'all_double_seeds.py'),'ten',str(models)],text=True,capture_output=True,check=True).stdout==(P/'double10.txt').read_text()
    terms=[]
    for nm,args,source in cases:
        stats=(P/f'{tag}_{nm}.log').read_text();raw=(P/f'{tag}_{nm}_surv.txt').read_text()
        if '--run' in sys.argv:
            with source.open() as stream:
                result=run([str(solver),*map(str,args)],stdin=stream,text=True,capture_output=True,check=True)
            assert result.stdout==stats and result.stderr==raw,nm
        rows=[list(map(int,l.split())) for l in stats.splitlines()]
        assert [r[0] for r in rows]==list(range(args[0],args[1]+1))
        assert sum(r[5] for r in rows)==len(raw.splitlines())
        print(nm,'seeds',len(rows),'nodes',sum(r[2] for r in rows),'presentations',len(raw.splitlines()),flush=True)
        for line in raw.splitlines():
            _,*masks=line.split();F=list(map(int,masks))
            assert len(set(F))==len(F)==18 and all(t.bit_count()==4 for t in F)
            assert all(a&b for a,b in combinations(F,2)) and all(not sf(*q) for q in combinations(F,3))
        terms.append(raw)
    reps=run([str(canon)],input=''.join(terms),text=True,capture_output=True,check=True).stdout
    assert reps==(P/f'{tag}_orbits.txt').read_text()
    Hs={tuple(map(int,line.split()[1:])) for line in reps.splitlines()}
    records={tuple(H):cert for H,cert in map(json.loads,(P/f'{tag}_prices.jsonl').read_text().splitlines())}
    assert Hs==set(records)
    for H,(d,w,b) in records.items():
        ts,cs=system(H,reserve);assert b==replay(len(ts),cs,d,w) and b<(39-reserve)*d
    print('orbits',len(Hs),'reserved empties',reserve,'largest reduced bound',max(b/d for d,w,b in records.values()),'required',39-reserve,flush=True)
