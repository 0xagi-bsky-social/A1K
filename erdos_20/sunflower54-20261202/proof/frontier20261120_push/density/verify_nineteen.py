"""Check the full maximum-link index domain and merge successful named searches."""
from pathlib import Path
from check_maxeight import parse
from collections import Counter
import argparse
ROOT=Path(__file__).resolve().parent

def expected(k,b=12):
    p=ROOT/f'all_low_{k}.txt' if k<=9 else ROOT.parent/'stars'/f'eligible_{k}.txt'
    raw=[tuple(map(int,l.split())) for l in p.read_text().splitlines()]
    return {i for i,L in enumerate(raw) if max(L).bit_length()<=b and
            (k!=9 or any(not(a&b) for a in L for b in L))}

def verify(k,files,ids=None,b=12):
    full=expected(k,b);seen=set();counts=[]
    for f in files:
        tab=parse(Path(f).read_text())
        assert set(tab)<=expected(k)
        hits={i for i,(_,_,cut,wit) in tab.items() if not cut and not wit and i in full}
        counts.append((str(f),len(hits-seen)));seen|=hits
    if ids is not None:ids.write_text(''.join(str(i)+'\n' for i in sorted(full-seen)))
    return len(full),len(full-seen),counts

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('k',type=int);p.add_argument('files',nargs='+')
    p.add_argument('--labels',type=int,default=12);p.add_argument('--ids',type=Path);p.add_argument('--require-zero',action='store_true')
    a=p.parse_args();n,left,counts=verify(a.k,a.files,a.ids,a.labels)
    print('maximum',a.k,'input',n,'remaining',left,'closed',counts)
    if a.require_zero:assert not left
