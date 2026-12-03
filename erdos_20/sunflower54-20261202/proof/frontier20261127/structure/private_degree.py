"""Check degree-two and private-endpoint consequences directly from the rank-three links."""
from collections import Counter,defaultdict
from itertools import combinations_with_replacement
from pathlib import Path

root=Path(__file__).resolve().parents[2]/'frontier20261120_push'/'next'
def bits(e):
    return [1<<j for j in range(e.bit_length()) if e>>j&1]
def family_links():
    rec=defaultdict(list)
    for l in (root/'all_links.txt').open():
        d,*K=map(int,l.split())
        if d>=14:rec[d].append(K)
    return rec
def main():
    db=family_links();hit=[]
    for i,K in enumerate(db[17]):
        for x in set(b for e in K for b in bits(e)):
            pair=[e for e in K if x&e]
            if len(pair)!=2 or pair[0]&pair[1]!=x:continue
            if any(not any(f!=e and (e^x)&f==e^x for f in K) for e in pair):continue
            tags=[]
            for e in pair:
                c=Counter(f&e for f in K if f!=e)
                tags.append(tuple(sorted(4*c[e^b]+c[b] for b in bits(e))))
            hit.append((i,x.bit_length()-1,tags))
    assert hit==[(7,3,[(2,2,5),(2,2,5)])];print('17-root placements for degree two:',hit)
    local=[]
    for e in range(4):
        u=11-e
        if u<=10:local.append((28-u,(10,u,u)))
    assert local==[(18,(10,10,10)),(19,(10,9,9)),(20,(10,8,8))]
    for g,(a,b,c) in local:
        path=Path(__file__).resolve().parents[1]/'board17_general'/f'global_three_{a}_{b}_{c}_{g}.log'
        assert 'relaxed neighborhoods 0' in path.read_text() or ' 0 0 0 0' in path.read_text().splitlines()[-1]
        print('forbidden fiber sizes',g,(a,b,c),path.name)
    for d in (16,17,18):
        c=Counter()
        for K in db[d]:
            deg=Counter(b for e in K for b in bits(e));leaves=set()
            for e in K:
                for b in bits(e):
                    if deg[b]==1 and any(z!=e and (e^b)&z==e^b for z in K):leaves.add(b)
            c[len(leaves)]+=1
        print('degree',d,'distribution of possible repeated private endpoints',sorted(c.items()))
        assert max(c)==(6 if d==16 else 2)

if __name__=='__main__':main()
