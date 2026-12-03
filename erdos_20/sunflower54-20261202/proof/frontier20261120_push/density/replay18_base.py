"""Recompute the full 18-site degree-price bound and its four-profile high tail."""
from pathlib import Path
import hashlib,json,os,subprocess,sys,tempfile
import verify_transport as V
ROOT=V.ROOT
def main():
    V.BOARD=18;V.TARGET=12996
    ns=list(V.profiles())
    inv=sorted({(s,*n[6:10],sum(n[10:])) for n in ns for s in range(1+int(n[16]>0))})
    assert all(sum(r[1:5])<=7 and sum(r[1:])==18 for r in inv)
    with tempfile.TemporaryDirectory(prefix='sf18_degree_replay_') as tmp:
        p=Path(tmp);env=dict(os.environ,SUNFLOWER_BOARD='18',SUNFLOWER_REPLAY_DIR=str(p))
        subprocess.run([sys.executable,str(ROOT/'mark_sites.py')],env=env,cwd=p,check=True)
        assert (p/'marked_sites.txt').read_bytes()==(ROOT/'marked_sites.txt').read_bytes()
        (p/'inventories.txt').write_text(''.join(' '.join(map(str,x))+'\n' for x in inv))
        rays=(ROOT/'board_18/renewed_rays.txt').read_bytes()
        ws=[tuple(map(int,l.split())) for l in rays.splitlines()]
        assert all(len(w)==29 and w[28]==100000 and min(w[24:28])>=0 for w in ws)
        (p/'renewed_rays.txt').write_bytes(rays)
        subprocess.run(['g++','-O3','-std=c++20',str(ROOT/'mark_caps.cpp'),'-o',str(p/'price')],check=True)
        with (p/'renewed_caps.txt').open('w') as f:
            subprocess.run([str(p/'price'),'renewed_rays.txt'],stdout=f,stderr=subprocess.DEVNULL,cwd=p,check=True)
        assert (p/'renewed_caps.txt').read_bytes()==(ROOT/'board_18/renewed_caps.txt').read_bytes()
        subprocess.run([sys.executable,str(ROOT/'census_sieve.py'),'renewed'],env=env,cwd=p,check=True)
        result=json.loads((p/'renewed_residual.json').read_text())
        assert result==json.loads((ROOT/'board_18/renewed_residual.json').read_text())
        print('distinct profiles',len(ns),'inventories',len(inv),'rays',len(ws),'remaining at 13656',sum(w>=13656*100000 for w,n,s in result),flush=True)
    subprocess.run([sys.executable,str(ROOT/'replay_pair_prices.py')],cwd=ROOT,check=True)
if __name__=='__main__':main()
