"""Integer enumeration of degree profiles after classifying all intersecting 9-cores at N=28."""
from collections import Counter
from pathlib import Path
import json

P=Path(__file__).resolve().parent
def make():
    keep=[]
    def visit(d,r,deg):
        if d<3:
            if r:return
            v=sum(deg);k=deg[8]
            # A ground set of 6 supports at most three cap-two four-sets: their complementary pairs are disjoint.
            empty=0 if v<=16 else 1 if v<=18 else 3 if v==19 else 9
            h=min(28,k*empty)
            cap=sum(n*(i*i+2*(i*i//4)) for i,n in enumerate(deg))
            if cap>=1176-2*h:keep.append(dict(support=v,counts=deg[3:],score_upper=cap,nine_upper=h))
            return
        for count in range(r//d+1):
            nxt=deg[:];nxt[d]=count
            visit(d-1,r-d*count,nxt)
    visit(8,112,[0]*9)
    return keep

if __name__=='__main__':
    D=make();stats={}
    for s in sorted({q['support'] for q in D}):
        rows=[q for q in D if q['support']==s]
        stats[s]=[len(rows),min(q['counts'][-1] for q in rows),max(q['counts'][-1] for q in rows)]
    assert set(stats)==set(range(14,20)) and min(q['counts'][-1] for q in D)==2
    print('profiles by support: count, minimum and maximum degree-eight points',stats)
    print('total',len(D))
    (P/'profiles.json').write_text(json.dumps(D,separators=(',',':'))+'\n')
