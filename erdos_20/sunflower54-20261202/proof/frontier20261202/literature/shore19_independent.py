"""Independent construction of saturated seven-links and row-packing decision."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb

def flower(a,b,c):
    return ((a&b)^ (b&c))==0 and ((b&c)^(a&c))==0

def masks(s,k):
    return [sum(1<<v for v in subset) for subset in combinations(range(s),k)]

@cache
def canonical(s, family):
    def image(perm):
        return tuple(sorted(sum(1<<perm[v] for v in range(s) if t>>v&1) for t in family))
    return min(image(perm) for perm in permutations(range(s)))

@cache
def halves(s,k):
    # orbit deletion makes this a generation over all labelled families;
    # all permutations of an accepted orbit are crossed off immediately.
    edges=masks(s,3)
    candidate={f for f in combinations(sorted(edges),k)
               if all(a&b for a,b in combinations(f,2))
               and not any(flower(a,b,c) for a,b,c in combinations(f,3))
               and all(any(t>>v&1 for t in f) for v in range(s))}
    reps=[]
    while candidate:
        f=min(candidate);reps.append(f)
        for p in permutations(range(s)):
            candidate.discard(tuple(sorted(sum(1<<p[v] for v in range(s) if t>>v&1) for t in f)))
    return tuple(reps)

def placements(star, targets=None):
    fixed=[(1<<10)|e for e in star]
    donor=[r for r in masks(10,4) if all(r&t for t in fixed)]
    size=len(donor)
    all_mask=(1<<size)-1
    neighbours=[0]*size
    blockers=[[0]*size for _ in donor]
    for i,j in combinations(range(size),2):
        x,y=donor[i],donor[j]
        if x&y and not any(flower(x,y,f) for f in fixed):
            neighbours[i]|=1<<j;neighbours[j]|=1<<i
    # Every subsequent selected row must avoid a sunflower with any pair
    # of already chosen exterior rows, in addition to the two-row constraints.
    for i,j,k in combinations(range(size),3):
        if flower(donor[i],donor[j],donor[k]):
            blockers[i][j]|=1<<k;blockers[i][k]|=1<<j;blockers[j][k]|=1<<i
    cover=[sum(1<<j for j,r in enumerate(donor) if r>>v&1) for v in range(10)]
    original=[sum(bool(f>>v&1) for f in fixed) for v in range(10)]
    nodes=0
    def solve(avail,selected,need):
        nonlocal nodes
        nodes+=1
        if any(n<0 for n in need):return False
        if all(n==0 for n in need):return True
        for x,n in enumerate(need):
            if n==0:avail &= ~cover[x]
        if 4*avail.bit_count()<sum(need):return False
        trial=[]
        for x,n in enumerate(need):
            if not n:continue
            cnt=(avail&cover[x]).bit_count()
            if cnt<n:return False
            trial.append((comb(cnt,n),x))
        _,x=min(trial)
        opts=avail&cover[x]
        # Branch over an unordered subset of all remaining rows at x.
        # A processed x will be absent from every subsequent row.
        def place(left,pool,chosen,rem):
            if not left:return solve(pool&~cover[x],chosen,rem)
            ids=pool&cover[x]
            while ids.bit_count()>=left:
                bit=ids&-ids;i=bit.bit_length()-1;ids-=bit
                pool &= ~bit
                future=pool&neighbours[i]
                for j in chosen:
                    a,b=sorted((i,j));future &= ~blockers[a][b]
                next_rem=tuple(v-int(bool(donor[i]>>j&1)) for j,v in enumerate(rem))
                if min(next_rem)>=0 and place(left-1,future,chosen+(i,),next_rem):return True
            return False
        return place(need[x],avail,selected,need)
    if targets is None:
        targets=[tuple(7-int(x==deficient) for x in range(10)) for deficient in range(10)]
    for target in targets:
        need=tuple(t-d for t,d in zip(target,original))
        assert sum(need)%4==0 and min(need)>=0
        if solve(all_mask,(),need):return True,nodes
    return False,nodes

def main():
    records=[];counts=Counter()
    for s in range(4,7):
        for t in range(4,11-s):
            for a in halves(s,3):
                for b in halves(t,4):
                    star=tuple(sorted((*a,*(x<<s for x in b))))
                    assert len(star)==7 and sum(not(x&y) for x,y in combinations(star,2))==12
                    found,nodes=placements(star)
                    assert not found,(s,t,star)
                    records.append(nodes);counts[s,t]+=1
                    print('block sizes',s,t,'root',star,'nodes',nodes,'extensions',int(found),flush=True)
    print('independent root census',dict(sorted(counts.items())),'total',len(records),
          'degree-conditioned searches',10*len(records),'recursive systems',sum(records),'extensions 0',flush=True)
if __name__=='__main__':main()
