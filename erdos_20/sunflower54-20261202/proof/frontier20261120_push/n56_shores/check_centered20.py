"""Independent bitset proof of the centered twenty-neighbor exclusion."""
from functools import cache
from itertools import combinations
from pathlib import Path
from collections import Counter
from centered20_seeds import seeds,P10,P9
ROOT=Path(__file__).resolve().parent
r=15<<12;p=1<<16
rows=[sum(1<<j for j in q)|(1<<b) for b in range(12,16) for q in combinations(range(12),3)]
index={a:i for i,a in enumerate(rows)};all_rows=(1<<len(rows))-1
through={i:sum(1<<j for j,a in enumerate(rows) if a>>i&1) for i in range(17)}

@cache
def trace(mask,actual):
    possible=all_rows
    for i in range(17):
        if mask>>i&1:
            if actual>>i&1:possible&=through[i]
            else:possible&=~through[i]
    return possible

def bad(x,y):return trace(x|y,x&y)
def selected(mask):
    while mask:
        b=mask&-mask;yield b.bit_length()-1;mask^=b

def upper(K,h=20):
    fixed=[p|t for t in P10]+[p|(t<<6) for t in (P9 if h==19 else P10)]+[r]+[(1<<12)|t for t in K]
    possible=all_rows
    for x,y in combinations(fixed,2):possible&=~bad(x,y)
    for x in fixed:
        if x in index:possible&=~(1<<index[x])
    if possible.bit_count()<22:return 'count',possible.bit_count()
    slot=sum(min((2 if i==12 else 10), (possible&through[i]).bit_count()) for i in range(12,16))
    if slot<22:return 'root fibres',slot
    # A coloring of the compatibility graph. Inside each color every pair
    # forms a forbidden sunflower with some one of the 29 fixed rows.
    uncolored=possible;colors=0
    while uncolored:
        colors+=1;cl=uncolored
        while cl:
            j=next(selected(cl));b=1<<j;cl^=b;uncolored^=b
            incompatible=0
            for x in fixed:incompatible|=bad(x,rows[j])
            cl&=incompatible
    return 'color',colors

if __name__=='__main__':
    import sys
    h=19 if '--nineteen' in sys.argv else 20
    known=[tuple(map(int,l.split())) for l in (ROOT/f'centered{h}_seeds.txt').read_text().splitlines()]
    assert seeds(h)==known
    out=Counter();peak=0
    for i,K in enumerate(known):
        method,bound=upper(K,h);out[method]+=1;peak=max(peak,bound)
        assert bound<22,(i,bound)
    print('seeds',len(known),'counts',dict(out),'greatest retained upper',peak,
          'required further useful rows',22)
