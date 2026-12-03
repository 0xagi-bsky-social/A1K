"""Recheck the final nineteen alignments by an upper coloring, without an extension search."""
from collections import Counter,defaultdict
from itertools import combinations,product
from eight_pairs import P,R,S,fresh,normalize,align

def sunflower(a,b,c):
    return (a^b)&c==0 and a&b&~c==0

def check():
    opts=defaultdict(set)
    for l in (P/'lowtwo_eight_stars.txt').open():
        s,*f=map(int,l.split())
        if s in (2,4):opts[s].add(normalize(f))
    done=set();stats=Counter()
    for f,g in product(sorted(opts[2]),sorted(opts[4])):
        for z in align(f,g,4,16):
            if (f,z) in done:continue
            done.add((f,z));base=set(f+z+(R,S))
            if any(sunflower(*trio) for trio in combinations(base,3)):continue
            must=[r for r in base if not(r&R) or not(r&S)]
            outside=fresh(base); nextsite=max(x.bit_length() for x in base)
            supports=[sum(bits) for t in range(5) for bits in combinations(outside,t) if all(sum(bits)&r for r in must)]
            assert all(x.bit_count()>=3 for x in supports)
            extra=[1<<(nextsite+j) for j in range(8)]
            cand={x|e for x in supports for e in ([0] if x.bit_count()==4 else extra)}
            cand={x for x in cand if not any(sunflower(a,b,x) for a,b in combinations(base,2))}
            conflict={x:{y for y in cand if y!=x and (not(x&y) or any(sunflower(x,y,b) for b in base))} for x in cand}
            best=100
            for order in (sorted(cand),sorted(cand,reverse=True),sorted(cand,key=lambda x:len(conflict[x])),sorted(cand,key=lambda x:-len(conflict[x]))):
                classes=[]
                for x in order:
                    for grp in classes:
                        if grp<=conflict[x]:grp.add(x);break
                    else:classes.append({x})
                assert set().union(*classes)==cand
                assert all(y in conflict[x] for c in classes for x,y in combinations(c,2))
                best=min(best,len(classes))
            assert best<8;stats[len(cand),best]+=1
    assert len(done)==sum(stats.values())==19
    print('nineteen unions exhausted; candidate-count and checked color upper histogram',sorted(stats.items()))

if __name__=='__main__':check()
