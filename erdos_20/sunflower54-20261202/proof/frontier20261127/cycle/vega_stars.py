"""Necessary sizes of point stars in a dense 56-row Vega blow-up."""
from collections import Counter
from itertools import product
from pathlib import Path
import json


def inspect(adj, models):
    n = len(adj)
    neighbors = [sum(v << j for j,v in enumerate(r)) for r in adj]
    masks = []
    independent = []
    for m in range(1,1<<n):
        support = [i for i in range(n) if m & 1<<i]
        linked = [i for i in support if neighbors[i] & m]
        if any((neighbors[i] & m).bit_count()>1 for i in linked):continue
        if not linked:independent.append(support)
        free = sorted(set(support)-set(linked))
        masks.append((linked,free))
    maxima = Counter()
    valid = 0
    for b in models:
        degree = [sum(x*y for x,y in zip(r,b)) for r in adj]
        if any(sum(b[i] for i in s)>20 for s in independent):continue
        valid += 1
        upper = [d-8 for d in degree]
        best = 12
        for linked,free in masks:
            if any(degree[i]!=20 for i in linked):continue
            if len(linked)+sum(b[i] for i in free)<=best:continue
            for a in product(*(range(b[i],0,-1) for i in free)):
                sz = len(linked)+sum(a)
                if sz<=best:continue
                pops = dict(zip(free,a))
                pops.update((i,1) for i in linked)
                if any(sum(c*r[i] for i,c in pops.items())>u for r,u in zip(adj,upper)):continue
                best = sz
        maxima[best] += 1
    return valid, sorted(maxima.items())


if __name__=='__main__':
    for i,mu,nu,adj,models in json.loads(Path(__file__).with_name('vega_models.json').read_text()):
        print(i,mu,nu,inspect(adj,models),flush=True)
