"""Check the stronger-price proof with weaker, one-sided high-label eligibility."""
from pathlib import Path
import tempfile,os,subprocess,sys,shutil
from collections import Counter
ROOT=Path(__file__).resolve().parent
def main():
    with tempfile.TemporaryDirectory(prefix='sf19_one_side_') as tmp:
        p=Path(tmp);env=dict(os.environ,SUNFLOWER_REPLAY_DIR=str(p))
        shutil.copy(ROOT/'complete_rays.txt',p/'complete_rays.txt');shutil.copy(ROOT/'inventories.txt',p/'inventories.txt')
        with (p/'marked_sites.txt').open('w') as out:
            for d in range(10,17):
                for line in (ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines():
                    f=list(map(int,line.split()))
                    cnt=[Counter(a&b for b in f if b!=a) for a in f]
                    s=[z[0] for z in cnt];t=[sum(v for k,v in z.items() if k.bit_count()==2) for z in cnt]
                    W=3*d*d+3*sum(s)-sum(t)
                    g=17 if d==16 and W==1008 else d
                    size=max(f).bit_length();data=[g,W,size]
                    for x in range(size):
                        rows=[i for i,a in enumerate(f) if a>>x&1];q=len(rows)
                        charge=sum(3*(23-d-s[i])+t[i] for i in rows)
                        ad=[]
                        for spec in (0,1):
                            extra=int(spec and g!=16)
                            ok=[m for m in range(6,10) if q<=m+d-18 and all(2*m-q+d+s[i]+46+extra>=76+t[i] for i in rows)]
                            ad.append(sum(1<<(m-6) for m in ok))
                        data.extend((sum(1<<i for i in rows),q,charge,*ad))
                    print(*data,file=out)
        subprocess.run(['g++','-O3','-std=c++20',str(ROOT/'mark_caps.cpp'),'-o',str(p/'price')],check=True)
        with (p/'complete_caps.txt').open('w') as out:
            subprocess.run([str(p/'price'),'complete_rays.txt'],cwd=p,stdout=out,stderr=subprocess.DEVNULL,check=True)
        subprocess.run([sys.executable,str(ROOT/'census_sieve.py'),'complete'],cwd=p,env=env,check=True)
    print('One-sided admissibility run complete.')
if __name__=='__main__':main()
