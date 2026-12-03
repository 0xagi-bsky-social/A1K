"""Ordered mark of a degree-eighteen and a degree-seventeen link, allowing codegree one."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
sys.path[:0]=[str(H.parent/'adjacent'),str(H.parent)]
import domains
from catalogue_domains import components,old
def shapes():
    pairs=tuple(tuple(line.split()) for line in (H.parent/'shapes17.txt').read_text().splitlines())
    for names,line in zip(pairs,(old/'eligible_17.txt').read_text().splitlines()):
        for name,(_,block) in zip(names,components(map(int,line.split()))):
            if name not in domains.shape:
                domains.shape[name]={tuple(i for i in range(e.bit_length()) if e>>i&1) for e in block}
    return pairs
if __name__=='__main__':
    domains.H=H
    domains.main(shapes())
