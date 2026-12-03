"""Exact blocker masks and subset separation for the external traces of any fixed point link."""
from itertools import combinations
from pathlib import Path
import numpy as np

def blocker_mask(link, trace):
    """Bit i says this exterior row blocks the private clone of link triple i."""
    result=0
    for i,a in enumerate(link):
        if a&trace==a or any(i!=j and (a&b)==(a&trace)==(b&trace) for j,b in enumerate(link)):
            result|=1<<i
    return result

def blocker_masks(link,traces):
    return [blocker_mask(link,t) for t in traces]

def violations(members,link,traces,weights,tol=0):
    """Return all violated nonempty subsets for any fractional or integral exterior weights.

    Each trace is an integer bitset on the literal support of the link. Weights are
    counts of exterior rows with that trace. They can also represent a candidate LP point.
    """
    d=len(link);full=(1<<d)-1
    b=blocker_masks(link,traces);w=np.asarray(weights)
    assert len(w)==len(b) and w.ndim==1
    subs=np.zeros(full+1,dtype=w.dtype);np.add.at(subs,b,w)
    total=subs.sum()
    for i in range(d):
        step=1<<i;flat=subs.reshape(-1,2*step);flat[:,step:]+=flat[:,:step]
    result=[]
    for s in range(1,full+1):
        wanted=s.bit_count()+members-54
        got=total-subs[full^s]
        if got+tol<wanted:result.append((s,wanted,got.item()))
    return result

def test():
    link=[0b000111,0b111000,0b011001,0b101010]
    ts=[i for i in range(64) if i.bit_count()<=4];ws=[(3*t+5)%6 for t in ts]
    masks=blocker_masks(link,ts)
    for S in range(1,16):
        direct=[i for i,t in enumerate(ts) if any(S>>j&1 and
               (all(not(a&~t) for a in (r,)) or any(k!=j and (r&z)==(r&t) and (z&t)==(r&t)
                 for k,z in enumerate(link))) for j,r in enumerate(link))]
        assert direct==[i for i,x in enumerate(masks) if x&S]
    for ws in (ws,[0]*len(ts),[(1 if i%17==0 else 0) for i in ts]):
        expected=[(s,s.bit_count()+1,sum(w for b,w in zip(masks,ws) if b&s)) for s in range(1,16)]
        expected=[x for x in expected if x[2]<x[1]]
        assert violations(55,link,ts,ws)==expected
    print('blocker predicates and all nonempty subset prices match literal sums in three controls')
if __name__=='__main__':test()
