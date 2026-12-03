"""Enumerate degree-seventeen star placements in the saturated Vega class models."""
import json,sys
from itertools import product
from pathlib import Path

here=Path(__file__).resolve().parent


def placements(adj,b,d):
    degree = [sum(a*c for a,c in zip(row,b)) for row in adj]
    n=len(b)
    def search(index, left, counts, inside):
        if left<0 or left>sum(b[index:]):return
        if index==n:
            if left==0:yield tuple(counts)
            return
        for x in range(min(b[index],left)+1):
            nb=inside[index]
            if x and (nb>1 or (nb and (x>1 or degree[index]<20))):continue
            touch=[j for j,v in enumerate(adj[index]) if v]
            if any(inside[j]+x>degree[j]-8 or
                   (j<index and counts[j] and inside[j]+x and
                    (inside[j]+x>1 or counts[j]>1 or degree[j]<20)) for j in touch):continue
            for j in touch:inside[j]+=x
            yield from search(index+1,left-x,counts+[x],inside)
            for j in touch:inside[j]-=x
    return search(0,d,[],[0]*n)


def main():
    d=int(sys.argv[1]) if len(sys.argv)>1 else 17
    out=[]
    for i,mu,nu,adj,models in json.loads((here/'vega_models.json').read_text()):
        marked=[]
        for j,b in enumerate(models):
            for a in placements(adj,b,d):marked.append([j,a])
        print(i,mu,nu,'point degree',d,'placements',len(marked),flush=True)
        out.append(marked)
    (here/f'vega_profiles_{d}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')


if __name__=='__main__':main()
