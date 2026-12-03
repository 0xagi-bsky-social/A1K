"""Resume the serial maximum-pair branches after both common-multiplicity-four sweeps."""
import subprocess,sys,time,re
from pathlib import Path
p=Path(__file__).resolve().parent
def complete(co):
    required={int(l.split()[0]) for l in (p/f'paired_fifteens_co{co}.txt').open()}
    for v in (17,18):
        for i in required:
            f=p/f'allpair_{v}_{co}_{i}.out'
            if not f.exists() or not re.search(r'open \d+ peak pool \d+\s*$',f.read_text()):return False
            assert re.search(r'open 0 peak pool \d+\s*$',f.read_text()), f
    return True
while not complete(4):time.sleep(12)
with (p/'allpair_low.log').open('a') as out:
    for v in (17,18):
        subprocess.run([sys.executable,p/'low_pair_search.py',str(v),'build'],stdout=out,check=True)
    for c in (3,2,1):
        for v in (17,18):
            subprocess.run([sys.executable,'-u',p/'low_pair_search.py',str(v),str(c)],stdout=out,check=True)
        assert complete(c), c
