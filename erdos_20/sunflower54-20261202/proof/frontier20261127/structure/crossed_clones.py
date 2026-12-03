"""Exact two-sided trace cuts, with a literal comparison on small controls."""
from itertools import combinations
import numpy as np

def relation(link,trace):
    return tuple(sum(1<<j for j,b in enumerate(link) if a&b==a&trace==b&trace) for a in link)

def column(link,traces,X,Y):
    return [int(any(X>>i&1 and hits&Y for i,hits in enumerate(relation(link,t)))) for t in traces]

def separate(members,links,relations,weights,Y,tol=0):
    d=len(links);total=(1<<d)-1;weights=np.asarray(weights)
    assert 0<Y<=total and len(relations)==len(weights)
    masks=[sum(1<<i for i,b in enumerate(row) if b&Y) for row in relations]
    budget=np.zeros(total+1,dtype=weights.dtype);np.add.at(budget,masks,weights)
    mass=budget.sum()
    for j in range(d):
        step=1<<j;work=budget.reshape(-1,2*step);work[:,step:]+=work[:,:step]
    result=[]
    for X in range(1,total+1):
        if not X&Y:continue
        need=X.bit_count()+Y.bit_count()-d+members-54
        if need<=0:continue
        actual=mass-budget[total^X]
        if actual+tol<need:result.append((X,need,actual.item()))
    return result

def direct_test():
    K=[7,56,25,42];ts=[t for t in range(64) if t.bit_count()<=4]
    rel=[relation(K,t) for t in ts]
    def literal(t,X,Y):
        tip1,tip2=1<<6,1<<7
        return any(((K[i]|tip1)&(K[j]|tip2))==((K[i]|tip1)&t)==((K[j]|tip2)&t)
                   for i in range(4) for j in range(4) if X>>i&1 and Y>>j&1)
    for Y in range(1,16):
        rows={X:[int(literal(t,X,Y)) for t in ts] for X in range(1,16)}
        for X,col in rows.items():assert col==column(K,ts,X,Y)
        for n in (55,56):
            for weights in ([0]*len(ts),[int(t%9==2) for t in ts]):
                expected=[]
                for X,col in rows.items():
                    need=X.bit_count()+Y.bit_count()-4+n-54;got=sum(a*b for a,b in zip(col,weights))
                    if X&Y and got<need:expected.append((X,need,got))
                assert separate(n,K,rel,weights,Y)==expected
    print('all 225 ordered nonempty subset pairs; literal three-set tests on every trace, exact prices at both cardinalities')
if __name__=='__main__':direct_test()
