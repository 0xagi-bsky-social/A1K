"""Replay the author's two verification modes and compare their literal claims."""
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from math import comb,factorial
from hashlib import sha256
import json,shutil,sys
P=Path(__file__).resolve().parent
metadata=json.loads((P/'primary_sources.json').read_text())|json.loads((P/'supplement_primary.json').read_text())
for name in ('airr_exact.txt','airr_checker.txt','airr_rank3.json','airr_tower.json'):
    assert sha256((P/name).read_bytes()).hexdigest()==metadata[name]['sha256']
with TemporaryDirectory() as stage:
    pkg=Path(stage)/'source';pkg.mkdir();(pkg/'__init__.py').touch()
    for src,dest in [('airr_exact.txt','sunflower_exact.py'),('airr_checker.txt','sunflower_certifier.py')]:shutil.copyfile(P/src,pkg/dest)
    sys.path.insert(0,stage)
    from source.sunflower_certifier import verify_sunflower_certificate_exact as verify_certificate
    tower=json.loads((P/'airr_tower.json').read_text());rank3=json.loads((P/'airr_rank3.json').read_text())
    print('author certificate modes',verify_certificate(tower),verify_certificate(rank3))
    family=[frozenset(f) for f in rank3['family']]
    assert len(family)==len(set(family))==20 and all(len(a)==3 for a in family)
    assert not any(a&b==a&c==b&c for a,b,c in combinations(family,3))
    print('independent literal rank-three witness:',len(set.union(*map(set,family))),'points;',comb(len(family),3),'triples; zero sunflowers')
    tower['tower'][-1]={'k':4,'m':625,'lb':'4999/1000','ub':'5001/1000'}
    print('control accepted by unmodified arithmetic verifier',verify_certificate(tower))
    assert factorial(4)*2**4==384<625
    print('control m=625 exceeds the classical Erdos-Rado upper of 384 for M_3(4)')
