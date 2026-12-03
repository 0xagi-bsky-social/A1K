"""Verify sweep coverage against the physical source and optionally replay in another order."""
from catalogue import P,physical
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys,json
def main(V,N,replay):
    counts=Counter();models=0
    first=(4*N+V-1)//V
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'pairs'
        if replay:run(['c++','-std=c++20','-O3',f'-DBOARD_SIZE={V}','-DALT_ORDER',P/'pair14.cpp','-o',exe],check=True)
        literal=[]
        for d in range(16 if V==14 else 14,21):
            for f in physical(d):literal.append(' '.join(map(str,(d,*f))))
        assert (P/f'pair{V}_links.txt').read_text().splitlines()==literal
        for d in range(first,21):
            cover={}
            for path in P.glob(f'pair{V}_{N}_{d}*.jsonl'):
                for i,rec in map(json.loads,path.open()):
                    assert i not in cover or cover[i]==rec
                    cover[i]=rec
            expected={i for i,f in enumerate(physical(d)) if max(f).bit_length()<V}
            assert set(cover)==expected,(d,len(set(cover)),len(expected))
            for i in sorted(expected):
                r=cover[i];assert r['alignments']>0 and not r['open']
                if replay:
                    log=run([exe,str(N),str(d),str(i),'-1'],cwd=P,text=True,capture_output=True,check=True).stdout.splitlines()
                    assert len(log)==1;tokens=log[0].split()
                    assert tokens[:5]==['result',str(N),str(d),str(i),'-1']
                    rr={tokens[k]:int(tokens[k+1]) for k in (5,7,9,11,13,15)}
                    assert rr['threshold']==r['threshold'] and rr['alignments']==r['alignments'] and rr['open']==0
                    r=rr
                models+=1
                for k in ('alignments','pruned','leaves','colored','open'):counts[k]+=r[k]
            print('maximum degree',d,'physical models',len(expected),'cumulative',dict(counts),flush=True)
    print('board',V,'members',N,'alternate order',replay,'all models',models,'all outcomes',dict(counts),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]=='replay')
