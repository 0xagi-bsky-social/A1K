"""Exhaust the degree lists of the cyclic saturated graphs at a prescribed deficit."""
from itertools import combinations_with_replacement
from collections import Counter
def andrasfai(n,limit):
    total=60-n
    for k in range(1,(limit+20)//total+1):
        miss=total*k-20
        if miss<0:continue
        order=3*k-1
        count=Counter(); best=None; best_data=None
        for slots in combinations_with_replacement(range(order),miss):
            e=[0]*order
            for i in slots:e[i]+=1
            # The neighborhood of class j starts at j+k. Three such intervals cover the cycle,
            # and only class i is covered twice.
            b=[total-e[(i-k)%order]-e[i]-e[(i+k)%order] for i in range(order)]
            if min(b)<1:continue
            assert sum(b)==n
            assert all(sum(b[(i+j)%order] for j in range(k,2*k))==20-e[i] for i in range(order))
            cost=sum(x*y for x,y in zip(b,e))
            if best is None or cost<best:best=cost;best_data=b,e
            if cost<=limit:count[cost]+=1
        print(n,k,'minimum positive-size deficit',best,'within budget',dict(count),'sample',best_data,flush=True)
if __name__=='__main__':
    andrasfai(55,6)
    andrasfai(56,4)
