"""Six-site full grid after exclusion of all ten-member two-intersecting cores."""
from collections import Counter,defaultdict
from itertools import combinations, combinations_with_replacement, permutations,product
from functools import cache
from pair_hull import HERE, admissible
from fibres import MODELS
import json

@cache
def local(H):
    # In the point link the six fixed triples consist of one of two labels
    # with an edge of the same triangle. Other triples are singleton tails H
    # or a tagged exterior pair at either of the two labels.
    n=max(H,default=0).bit_length()
    p=1<<(n+6);q=p<<1
    fixed=tuple(v|sum(1<<(n+8+j) for j in z) for v in (p,q) for z in combinations(range(3),2))+H
    avail=[(1<<a)|(1<<b) for a,b in combinations(range(n+6),2)]
    # Normalize names of fresh points for the FIRST tagged group.
    def pools(label,F,canonical):
        singles=[z for z in avail if all(z&t for t in H) and admissible(z|label,F,0)]
        yield ()
        def visit(g,remaining):
            for i,z in enumerate(remaining):
                s=g+(z,)
                if canonical:
                    fresh=0
                    for t in s:fresh|=t>>n
                    # For this partial group we may demand an initial segment
                    # only at the point where the entire group is yielded.
                    ok=(fresh&(fresh+1))==0
                else:ok=True
                if ok:yield s
                if len(s)<3:
                    K=F+tuple(x|label for x in s)
                    yield from visit(s,[t for t in remaining[i+1:] if t&z and admissible(t|label,K,0)])
        yield from visit((),singles)
    choices=set()
    # Arrange fresh sites of a whole first group as an initial segment.
    for X in pools(p,fixed,True):
        if all((len(X),j) in choices for j in range(4)):continue
        F=fixed+tuple(p|e for e in X)
        for Y in pools(q,F,False):choices.add((len(X),len(Y)))
    return choices

def table():
    # Exact endpoint propagation already proved a<=7. Each such H is an
    # intersecting family by the existence of the fixed internal link rows.
    choices=defaultdict(set)
    for H in [(),*(h for h in MODELS if len(h)<=7)]:
        choices[len(H)].update(local(H))
    return choices

def sides(choices):
    opts=set()
    for qs in product(range(4),repeat=3):
        pick=[[a for a in range(8) if tuple(qs[j] for j in range(3) if j!=i) in choices[a]] for i in range(3)]
        for aa in product(*pick):
            # Each coordinate is (singleton count, count at its opposite pair).
            opts.add(tuple(sorted(zip(aa,qs))))
    return sorted(opts)

def pairs(opts):
    out=[]
    for i,A in enumerate(opts):
        a,p=zip(*A);ta=sum(a);pa=sum(p)
        for B in opts[:i+1]:
            b,q=zip(*B);tb=sum(b);pb=sum(q)
            e=48-ta-tb-pa-pb
            if e<0 or e+min(a)+min(b)<13 or e+max(a)+max(b)>20:continue
            if (max(a)==7 and tb>19) or (max(b)==7 and ta>19):continue
            if (min(a)>=1 and ta>20 and any(b[j]>=3 and any(q[k]==3 for k in range(3) if j!=k) for j in range(3))):continue
            if (min(b)>=1 and tb>20 and any(a[j]>=3 and any(p[k]==3 for k in range(3) if j!=k) for j in range(3))):continue
            if e>0 and pa+pb<4:continue
            out.append([e,A,B])
    return out
if __name__=='__main__':
    T=table()
    for a in sorted(T):print(a,sorted(T[a]),flush=True)
    opt=sides(T);P=pairs(opt);print('sides',len(opt),'pairs',len(P),'empties',Counter(r[0] for r in P),flush=True)
    (HERE/'grid_counts.json').write_text(json.dumps({'local':{k:sorted(v) for k,v in T.items()},'states':P},separators=(',',':'))+'\n')
