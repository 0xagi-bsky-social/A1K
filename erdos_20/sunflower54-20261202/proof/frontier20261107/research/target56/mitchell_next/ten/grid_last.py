"""Mark both actual rows of a grid-pair category in an integer profile."""
from itertools import combinations
from collections import Counter
from grid_lift import *
from trace_descent import dual
from eleven_ambient import admissible

def pathways(fixed,tag):
    n=max(fixed).bit_length()
    seen=set()
    for x in range(6,n+3):
        for y,z in combinations([a for a in range(6,n+3) if a!=x],2):
            if sorted({w for w in (x,y,z) if w>=n})!=list(range(n,max(x,y,z)+1)):continue
            # Canonical names of fresh labels in the ordered path.
            fresh={}
            canon=tuple(w if w<n else fresh.setdefault(w,n+len(fresh)) for w in (x,y,z))
            a,b,c=canon
            key=a,min(b,c),max(b,c)
            if key in seen:continue
            seen.add(key)
            pair=(tag|(1<<a)|(1<<b),tag|(1<<a)|(1<<c))
            if all(admissible(r,fixed+pair[:j],0) for j,r in enumerate(pair)):yield pair

def visit(cs,marked,todo,check=None):
    h=nd.td.TYPES[0];F=h+marked
    tr,gs=build(0,(),False,marked,tuple(sorted(cs.items())))
    if check is None or check[0]=='D':
        cert=dual(tr,gs) if check is None else check[1]
        if 9+len(marked)+checked(tr,gs,cert)<57:return ['D',cert]
        if check is not None:raise ValueError('invalid upper')
    if not todo:return None
    for tag in ([check[1]] if check is not None else todo):
        assert tag in todo and cs[tag]==2
        children=[]
        ways=list(pathways(F,tag));assert len(ways)==len(set(ways))
        if check is not None:assert len(ways)==len(check[2])
        for j,t in enumerate(ways):
            child=visit(cs,marked+t,[z for z in todo if z!=tag],None if check is None else check[2][j])
            if child is None:break
            children.append(child)
        if len(children)==len(ways):return ['S',tag,children]
    return None

def main(check):
    nd.install()
    P=pairs(sides(table()));cs=caps(P[2])
    assert cs=={0:12,**{z:4 for z in A+B},**{sum(s)-z:2 for s in (A,B) for z in s}}
    path=HERE/'grid_last.json'
    old=json.loads(path.read_text()) if check else None
    proofs=[]
    for i,H in enumerate(shapes(1,4)):
        u,c=evaluate(cs,1,H,old[i][1] if check and old[i][0]=='first' else None) if not check or old[i][0]=='first' else (57,None)
        if u<57:
            proofs.append(['first',c]);continue
        f=tuple(1|(h<<6) for h in H)
        proof=visit(cs,f,[1|2,1|32],None if not check else old[i][1])
        print('model',i,'proved',proof is not None,flush=True)
        proofs.append(['paths',proof])
    if not check:path.write_text(json.dumps(proofs,separators=(',',':'))+'\n')
    print('remaining', [i for i,(_,p) in enumerate(proofs) if p is None],flush=True)
if __name__=='__main__':main(sys.argv[1:]==['check'])
