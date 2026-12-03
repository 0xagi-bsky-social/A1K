"""Repeat the all-point exact-shore-degree exclusion without a solver."""
import re,subprocess,sys,tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def run(k):
    names={12:'twelve',11:'eleven',10:'ten',9:'nine',8:'eight'}
    label=names[k]+'_global';sl=ROOT.parent/'stars'
    nr=sum(len((sl/f'eligible_{d}.txt').read_text().splitlines()) for d in range(k,17))-1
    with tempfile.TemporaryDirectory(prefix='sf_global_shore_') as tmp:
        t=Path(tmp);exe=t/'enumerate';pool=t/'candidates'
        subprocess.run(['g++','-O3','-mpopcnt','-std=c++20',str(ROOT/'split_twenty.cpp'),'-o',str(exe)],check=True)
        rec=subprocess.run([str(exe),str(ROOT),str(k),'all',str(pool),'all_exact'],check=True,capture_output=True,text=True).stdout
        assert rec==(ROOT/(label+'.log')).read_text()
        assert len(rec.splitlines())==nr and pool.stat().st_size==(ROOT/(label+'.txt')).stat().st_size==0
        groups=[tuple(map(int,g)) for g in re.findall(r'\[(\d+),(\d+),(\d+),(\d+)\]',rec)]
        assert groups and all(i==k and surviving==budget==0 for i,n,surviving,budget in groups)
        print('shore degree',k,'full point links',nr,'marked roots',sum(g[1] for g in groups),'unresolved budgets 0, surviving extensions 0')
if __name__=='__main__':run(int(sys.argv[1]))
