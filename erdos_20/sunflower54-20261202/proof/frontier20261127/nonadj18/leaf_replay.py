"""Independent enumeration via bit vectors of traces and literal inclusion/exclusion."""
from functools import cache, lru_cache
from itertools import combinations,permutations,product
from math import comb
from pathlib import Path
H=Path(__file__).resolve().parent
ten=["012","015","023","034","045","124","134","135","235","245"]
def union(s):return sum(1<<i for i in s)
edges=tuple(tuple(map(int,e)) for e in ten)
def faces(f,pi):return tuple(sorted(union(pi[i] for i in e) for e in f))
orb=sorted(set(faces(edges,p) for p in permutations(range(6))))
group=[p for p in permutations(range(6)) if faces(edges,p)==faces(edges,range(6))]
assert len(orb)==12 and len(group)==60
@cache
def sym(w):
    o={tuple(w[i] for i in g) for g in group}
    return min(o),len(o)
@cache
def midsym(w):return len(set(permutations(w)))
@cache
def by_n(n):
    traces=[union(s) for k in range(5) for s in combinations(range(n),k)]
    whole=(1<<len(traces))-1
    # Store a bitmap of trace indices for each point on the board.
    per=[]
    for i in range(n):
        arr=bytearray((len(traces)+7)//8)
        for j,t in enumerate(traces):
            if t>>i&1:arr[j>>3]|=1<<(j&7)
        per.append(int.from_bytes(arr,'little'))
    return traces,whole,per
@lru_cache(maxsize=200000)
def condition(n,m,allin):
    _,whole,per=by_n(n)
    out=whole
    while m:
        v=m&-m;m^=v
        point=per[v.bit_length()-1]
        out&=point if allin else whole^point
    return out
fixed_far=faces(edges,range(6,12))
def near(mids,leaf):
    return tuple((1<<h)|(1<<a)|(1<<b) for h in (0,1) for a,b in combinations(mids,2))+(3|(1<<leaf),)
first=near((2,3,4),5)+fixed_far
fixed_members=first+(3,)
assert len(set(first))==17
@lru_cache(maxsize=100000)
def admissible(n,b):
    _,whole,_=by_n(n)
    for a in first:
        whole&=~(condition(n,a&b,True)&condition(n,a^b,False))
    return whole
def main():
    checked=weight=layouts=traces_count=largest=0
    seen=set()
    for line in (H/'leaf_boards.txt').read_text().splitlines():
        n,*board=map(int,line.split());h,j=board[:4],board[4:]
        assert len(j)==6 and len(set(board))==10 and min(board)>=2
        assert set(range(12))|set(board)==set(range(n))
        w=tuple(int(i in h)+2*int(i in j) for i in range(2,12))
        k,far_weight=sym(w[4:])
        key=(tuple(sorted(w[:3])),w[3],k)
        assert key not in seen;seen.add(key)
        weight+=midsym(w[:3])*far_weight
        checked+=1
        traces,whole,_=by_n(n)
        for leaf in h:
            nearrows=near(tuple(x for x in h if x!=leaf),leaf)
            nearok=whole
            for b in nearrows:nearok&=admissible(n,b)
            for labelled in orb:
                farrows=tuple(sum(1<<j[t] for t in range(6) if e>>t&1) for e in labelled)
                legal=nearok
                for b in farrows:legal&=admissible(n,b)
                assert not legal&1
                forced=fixed_members+nearrows+farrows
                assert len(forced)==35
                total=0
                while legal:
                    bit=legal&-legal;legal^=bit;t=traces[bit.bit_length()-1];k=t.bit_count()
                    total+=1 if k==4 else max(0,{1:20,2:6,3:2}[k]-sum(t&f==t for f in forced))
                largest=max(largest,total);layouts+=1;traces_count+=len(traces)
    assert weight==sum(comb(10,a)*comb(10-a,b) for a in range(5) for b in range(7) if a+b<=10)
    # All forced layouts are compatible in the primary. Omitting this constraint here is safe.
    assert checked==796 and layouts==38208 and traces_count==103646112 and largest==11
    print('weighted support coverage',weight,'orbits',checked,'orientations',layouts,'trace tests',traces_count,'maximum outsiders',largest)
if __name__=='__main__':main()
