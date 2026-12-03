"""Exact search when the three-view relaxation leaves a small rooted residual."""
from functools import cache
import sys
import numpy as np
from row_consistency import trial,all_roots,weight

def solve(root,cap,co,budget):
    data=trial(root,cap,True,co)
    if len(data)!=3:
        print('initial exclusion',root,cap,co,data,flush=True);return
    domains,rows,edgecols=data;K=all_roots()[root]
    begin=sum(weight(K,e) for e in K)
    # Each slot has a small set of degree/weight choices and one common
    # trace word at each row containing it. Dominate equal-word options
    # only at the same point degree.
    spots=[]
    for j,ds in enumerate(domains):
        seen={}
        for x in ds.tolist():
            key=(x[0],*x[4::3]);seen[key]=max(seen.get(key,0),x[1])
        spots.append([(k[0],w,*k[1:]) for k,w in seen.items()])
    states=[list(map(tuple,g.tolist())) for g in rows]
    counts=[0,0]
    def recurse(allowed,cells):
        counts[0]+=1
        if counts[0]>budget:
            return True
        while True:
            lengths=sum(map(len,allowed))+sum(map(len,cells))
            for e,coords in enumerate(edgecols):
                for k,(j,_,_,c) in enumerate(coords):
                    pos=(c-4)//3+2
                    at={t[pos] for t in allowed[j]}
                    cells[e]=[t for t in cells[e] if t[k] in at]
                    if not cells[e]:return False
                for k,(j,_,_,c) in enumerate(coords):
                    pos=(c-4)//3+2
                    at={t[k] for t in cells[e]}
                    allowed[j]=[t for t in allowed[j] if t[pos] in at]
                    if not allowed[j]:return False
            bydegree=[]
            for gs in allowed:
                book={}
                for d,w,*_ in gs:book[d]=max(w,book.get(d,0))
                bydegree.append(tuple(book.items()))
            def join(x,y):
                ret={}
                for a,w in x.items():
                    for b,z in y:
                        if a+b<=204:ret[a+b]=max(ret.get(a+b,0),w+z)
                return ret
            left=[{0:0}];right=[{0:0}]
            for g in bydegree:left.append(join(left[-1],g))
            for g in reversed(bydegree):right.append(join(right[-1],g))
            if left[17].get(204,-100000)+begin<11952:return False
            for j,g in enumerate(allowed):
                rest=join(left[j],right[16-j].items())
                allowed[j]=[t for t in g if rest.get(204-t[0],-100000)+t[1]+begin>=11952]
                if not allowed[j]:return False
            if sum(map(len,allowed))+sum(map(len,cells))==lengths:break
        choices=[(len(g),e,g) for e,g in enumerate(cells) if len(g)>1]
        if not choices:
            counts[1]+=1;return True
        _,e,g=min(choices)
        for t in g:
            nextc=cells.copy();nextc[e]=[t]
            if recurse(allowed.copy(),nextc):return True
        return False
    answer=recurse(spots,states)
    print('root',root,'cap',cap,'codegree',co,'nodes',counts[0],'complete compatible choices',counts[1],
          'budget',budget,'excluded',not answer,flush=True)
if __name__=='__main__':solve(*map(int,sys.argv[1:]))
