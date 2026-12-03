"""Price hypothetical single-high twenty-neighborhoods at their common two-point links."""
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import sys
import json
here=Path(__file__).resolve().parent
catalogue=here.parents[1]/'frontier20261120_push/next/all_links.txt'

def signature(link,bit):
    edges=[r^bit for r in link if r&bit];sizes=[]
    while edges:
        mask=edges.pop();length=1
        while True:
            j=next((j for j,e in enumerate(edges) if e&mask),None)
            if j is None:break
            mask|=edges.pop(j);length+=1
        sizes.append((length,mask.bit_count()))
    return tuple(sorted(sizes))

def value(link):
    n=len(link)
    pairs=Counter((r&s).bit_count() for r,s in combinations(link,2))
    return 3*pairs[0]-pairs[2]+3*n*(n-1)//2

def main():
    n=int(sys.argv[1]) if len(sys.argv)>1 else 20
    maxima=((8,9,10,11) if n==19 else (9,10,11)) if len(sys.argv)<3 else tuple(map(int,sys.argv[2:]))
    table=defaultdict(dict);table[()][0]=0
    for l in catalogue.open():
        d,*K=map(int,l.split())
        if d>7 or max(K).bit_length()>13:continue
        j=value(K)
        for s in {signature(K,1<<v) for v in range(13)}:
            table[s][d]=max(table[s].get(d,-1),j)
    result=defaultdict(dict);index=Counter();status=Counter()
    for l in catalogue.open():
        d,*K=map(int,l.split())
        idx=index[d];index[d]+=1
        if d not in maxima or max(K).bit_length()>13:continue
        counts=[sum(bool(f&1<<v) for f in K) for v in range(13)]
        if any(sum(counts[v] for v in range(13) if f>>v&1)>21-n+d for f in K):
            status[d,'row hit budget']+=1;continue
        # The product is symmetric in equal marked graphs.
        sigs=tuple(sorted(signature(K,1<<v) for v in range(13)))
        target=4*n-d
        if sigs not in result[d]:
            dp={0:0}
            for s in sigs:
                new={}
                for total,prev in dp.items():
                    for t,value_t in table[s].items():
                        y=total+t
                        if y<=target:
                            new[y]=max(new.get(y,-1),prev+value_t)
                dp=new
            result[d][sigs]=dp.get(target,-10000)
        score=result[d][sigs]+value(K)
        if score<3*n*(n-1):
            status[d,'joint integer score']+=1;continue
        status[d,'open']+=1
        print('retained',d,idx,'score',score,flush=True)
    print('coverage',sorted(status.items()),flush=True)
if __name__=='__main__':main()
