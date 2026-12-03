"""Test whether any low-deficit triangle-free supergraph can contain the Mycielski-Grotzsch graph."""
from collections import Counter
from itertools import combinations_with_replacement
from vega_models import graph,inverse


def search(n,budget):
    adj=graph(2,1,1);size=len(adj)
    masks=[sum(x<<i for i,x in enumerate(row)) for row in adj]
    inv=[[int(10*x) for x in row] for row in inverse(adj)]
    assert all([sum(a*b for a,b in zip(row,col)) for col in zip(*inv)]==
               [10*int(i==j) for j in range(size)] for i,row in enumerate(adj))
    weight=list(map(sum,inv))
    independent=[m for m in range(1<<size) if all(not (m&(1<<j) and m&t) for j,t in enumerate(masks))]
    deficit={m:10-sum(w for j,w in enumerate(weight) if m&(1<<j)) for m in independent}
    assert min(deficit.values())==0 and {m for m,v in deficit.items() if v==0}==set(masks)
    small=sorted((v,m) for m,v in deficit.items() if 1<=v<=4)
    def exceptional(left,start=0):
        if left==0:yield [];return
        for i in range(start,len(small)):
            v,m=small[i]
            if v>left:break
            for tail in exceptional(left-v,i):yield [m]+tail
    stats=Counter(); best=1000;example=None
    for total in range(budget+1):
        for defects in combinations_with_replacement(range(size),total):
            gap=sum(weight[i] for i in defects)-(580-10*n)
            if gap<0:continue
            e=[defects.count(i) for i in range(size)]
            stats['deficit vectors']+=1
            for bad in exceptional(gap):
                stats['weighted traces']+=1
                d=[20-e[i]-sum(m>>i&1 for m in bad) for i in range(size)]
                nums=[sum(x*y for x,y in zip(row,d)) for row in inv]
                if any(x<10 or x%10 for x in nums):continue
                b=[x//10 for x in nums]
                assert sum(b)+len(bad)==n
                stats['base size vectors']+=1
                ordinary=[sum(x*y for x,y in zip(row,b))+sum(int(not(M&m)) for m in bad)
                          for row,M in zip(adj,masks)]
                exc=[sum(x for x,M in zip(b,masks) if not(M&m))+
                     sum(i!=j and not(m&u) for j,u in enumerate(bad)) for i,m in enumerate(bad)]
                # The distinguished copy has its exact degrees 20-e. For any other vertex of an
                # ordinary class, each exceptional trace omitting its base representative removes
                # that particular possible edge from the ceiling of the exceptional vertex.
                exc=[v-sum(not(m&(1<<j)) and not(m&M) for j,M in enumerate(masks)) for m,v in zip(bad,exc)]
                lower=sum(e)+sum((h-1)*max(0,20-g) for h,g in zip(b,ordinary))+sum(max(0,20-g) for g in exc)
                if lower<best:best=lower;example=(e,b,bad)
                if lower<=budget:stats['not excluded']+=1
    print(n,budget,dict(stats),'minimum estimated deficit',best,'example',example,flush=True)


if __name__=='__main__':
    search(55,8);search(56,6)
