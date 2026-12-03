"""Rebuild all nineteen-site prices from the two literal catalogues. No LP solver."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import verify_transport as V
ROOT=Path(__file__).resolve().parent

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--intermediate',action='store_true',help='also verify the 380-candidate checkpoint')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sf19_sieve_') as temp:
        tmp=Path(temp);env=dict(os.environ,SUNFLOWER_REPLAY_DIR=str(tmp))
        V.TARGET=12996
        ns=list(V.profiles())
        inv=sorted({(s,*n[6:10],sum(n[10:])) for n in ns for s in range(1+int(n[16]>0))})
        assert all(0<=sum(a[1:5])<=7 and sum(a[1:])==19 for a in inv)
        (tmp/'inventories.txt').write_text(''.join(' '.join(map(str,a))+'\n' for a in inv))
        subprocess.run([sys.executable,str(ROOT/'mark_sites.py')],env=env,check=True,cwd=tmp)
        assert (tmp/'marked_sites.txt').read_bytes()==(ROOT/'marked_sites.txt').read_bytes()
        subprocess.run(['g++','-O3','-std=c++20',str(ROOT/'mark_caps.cpp'),'-o',str(tmp/'price')],check=True)
        for prefix in (['candidate','complete'] if args.intermediate else ['complete']):
            rays=(ROOT/f'{prefix}_rays.txt').read_bytes()
            ws=[list(map(int,l.split())) for l in rays.splitlines()]
            assert all(len(w)==29 and w[-1]==100000 and all(a>=0 for a in w[24:28]) for w in ws)
            (tmp/f'{prefix}_rays.txt').write_bytes(rays)
            with (tmp/f'{prefix}_caps.txt').open('w') as caps:
                subprocess.run([str(tmp/'price'),f'{prefix}_rays.txt'],cwd=tmp,stdout=caps,stderr=subprocess.DEVNULL,check=True)
            assert (tmp/f'{prefix}_caps.txt').read_bytes()==(ROOT/f'{prefix}_caps.txt').read_bytes()
            subprocess.run([sys.executable,str(ROOT/'census_sieve.py'),prefix],cwd=tmp,env=env,check=True)
            residual=json.loads((tmp/f'{prefix}_residual.json').read_text())
            assert residual==json.loads((ROOT/f'{prefix}_residual.json').read_text())
            print('rebuilt',prefix,'distinct raw profiles',len(ns),'inventories',len(inv),'rays',len(ws),'residual',len(residual),flush=True)
            if prefix=='complete':assert not residual
if __name__=='__main__':main()
