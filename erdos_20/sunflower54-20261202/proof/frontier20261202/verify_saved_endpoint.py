"""Read-only reconciliation of the archived endpoint files; needs only the Python standard library."""
from pathlib import Path
from hashlib import sha256
import json,re
base=Path(__file__).resolve().parent
lit=base/'literature'
def read(f):return json.loads(f.read_text())
def digest(f):
    h=sha256()
    with f.open('rb') as s:
        for part in iter(lambda:s.read(1<<20),b''):h.update(part)
    return h.hexdigest()

def main():
    endpoint=read(base/'endpoint_evidence.json')
    for rel,h in endpoint['dependencies'].items():assert digest(base/rel)==h,rel
    on=read(lit/'no_global19.json');st=read(lit/'global19_full_stage.json')
    for rel,h in on['artifacts'].items():assert digest(lit/rel)==h,rel
    for rel,h in st['sources'].items():assert digest(lit/rel)==h,rel
    catalogue=base.parent/'frontier20261120_push/next/all_links.txt'
    assert digest(catalogue)==st['catalogue_sha256']
    classes={9:[],10:[],11:[]}
    for line in catalogue.read_text().splitlines():
        d,*edges=map(int,line.split())
        if d in classes:classes[d].append(max(edges).bit_length())
    total_shards=total_ids=analytic=marks=nodes=0
    for b in (13,14):
        for d,spans in classes.items():
            row=on['degrees'][f'{b}_d{d}'];seen=set();tag=sha256()
            nmark=nnode=0;hist={}
            if b==13:
                for f in lit.glob(f'nineteen13_m14_d{d}*/*.json'):
                    r=read(f);hist[tuple(r['roots'])]=(r['stream_sha256'],r['generated'],r['nodes'])
            for f in sorted((lit/f'global19_{b}_{d}').glob('*.json')):
                r=read(f);ids=tuple(map(int,f.with_suffix('.ids').read_text().split()));assert list(ids)==r['roots'] and list(ids)==sorted(set(ids))
                assert not seen.intersection(ids) and (b,d)==(r['board'],r['degree']);seen.update(ids)
                output=f.with_suffix('.out');assert digest(output)==r['output_sha256']
                m=re.fullmatch(r'witnesses (\d+) closed (\d+) open 0 finished_input 1\n?',output.read_text());assert m and int(m[1])==int(m[2])==r['generated'] and not r['open']
                if b==13:assert hist[ids]==(r['stream_sha256'],r['generated'],r['nodes'])
                tag.update(f'{f.name} {digest(f)}\n'.encode())
                nmark+=r['generated'];nnode+=r['nodes'];total_shards+=1
            assert tag.hexdigest()==row['commitment_sha256']
            total_ids+=len(seen)
            if d==10:assert 1 not in seen;seen.add(1);analytic+=1
            assert seen=={i for i,s in enumerate(spans) if s<=b-1} and nmark==row['marked'] and nnode==row['nodes']
            assert len(seen)==row['covered']==row['domain'] and not row['open']
            nodes+=nnode;marks+=nmark
    assert (total_shards,total_ids,analytic,marks,nodes)==(915,58362,2,on['marked'],on['nodes'])
    print('Reconciled',len(endpoint['dependencies']),'dependency files,',total_shards,'shards,',total_ids,'enumerated root/support pairs plus',analytic,'analytic cases,',nodes,'nodes,',marks,'marked neighborhoods, 0 residual.')
    print('Read-only consistency replay. The mathematical completeness of the catalogues and the search/pruning arguments is established in the cited proofs.')
if __name__=='__main__':main()
