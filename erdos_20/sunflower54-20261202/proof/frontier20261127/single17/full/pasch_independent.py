"""Literal independent catalogue replay for the Pasch and non-Pasch branches."""
from itertools import combinations,permutations
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent;prior=D.parents[2]/'frontier20261120_push'
def sets(line):
    return [frozenset(i for i in range(a.bit_length()) if a>>i&1) for a in map(int,line.split())]
def has_nine(F):
    graph=[{j for j in range(i+1,len(F)) if t&F[j]} for i,t in enumerate(F)]
    def search(c,k):
        if k<=1:return len(c)>=k
        return any(search(c&graph[i],k-1) for i in c if len(c&graph[i])>=k-1)
    return search(set(range(len(F))),9)
def isolated(F,p):
    for W in combinations([t for t in F if p not in t],4):
        if len(set.union(*(set(t) for t in W)))!=6:continue
        if all(len(a&b)==1 for a,b in combinations(W,2)) and not any(a&b for a in W for b in F if b not in W):return True
    return False
def high():
    stat=Counter();accepted=set()
    for line in (prior/'next/rank3/eligible_14.txt').read_text().splitlines():
        F=sets(line)
        if has_nine(F):continue
        stat['types']+=1
        for q in set.union(*map(set,F)):
            rows=[t-{q} for t in F if q in t]
            if len(rows)!=2 or rows[0]&rows[1]:continue
            stat['2 matching']+=1
            rest=[t for t in F if q not in t]
            if any(z<=t for z in rows for t in rest):continue
            cells=tuple(sorted(tuple(sorted(sum(v in t for t in rest) for v in z)) for z in rows))
            if all(pair in ((2,3),(3,3)) for pair in cells):accepted.add(cells);stat['admitted']+=1
    assert accepted=={((3,3),(3,3))}
    print('high',dict(stat),sorted(accepted),flush=True)
def low():
    star=[sets((D.parent/f'first_{i}.txt').read_text()) for i in range(11)];numbers=Counter()
    for d,ext in ((7,True),(8,False)):
        for line in (prior/'density'/f'all_low_{d}.txt').read_text().splitlines():
            F=sets(line);sites=set.union(*map(set,F))
            for p in ([-1] if ext else sites):
                weights={t:sum(len(t&u) for u in F if u!=t) for t in F}
                if any(w>3+3*(p in t) for t,w in weights.items()):continue
                numbers[d,'admitted']+=1
                if isolated(F,p):numbers[d,'Pasch']+=1;continue
                assert not ext
                pair=[t-{p} for t in F if p in t];pfree=[t for t in F if p not in t];near=sorted(set.union(*map(set,pair)))
                for K in star:
                    ksites=set.union(*map(set,K))
                    for q in ksites:
                        old=[f-{q} for f in K if q in f];other=[f for f in K if q not in f]
                        if len(old)!=len(pair):continue
                        kN=set.union(*map(set,old))
                        if len(kN)!=len(near):continue
                        for image in permutations(kN):
                            m=dict(zip(near,image))
                            lift=lambda t:frozenset(m[i] for i in t)
                            if frozenset(map(lift,pair))!=frozenset(old):continue
                            numbers[d,'nonPasch embeddings']+=1
                            maxdeg={i:17 if i==p else 14 for i in sites}
                            for edge in pair:
                                A=lift(edge);R=A|{q};sigma=sum(not(f&R) for f in K)
                                extras=min(3,6-sum(A<=f for f in K)-sum(edge<=t for t in pfree))
                                for i in edge:
                                    count=sum(m[i] in f for f in K)+sum(i in t for t in pfree)
                                    maxdeg[i]=min(maxdeg[i],count+(7 if sigma>=8 else 8)+extras)
                            for t in F:
                                if p in t:
                                    pp=lift(t-{p});restored=pp|{q}
                                    h=sum(pp<=f for f in other);sigma=sum(not(f&restored) for f in K)
                                    bound=min(60,40+sigma+(14 if sigma>=8 else 15))
                                else:
                                    h=int(t<=m.keys() and lift(t) in K)
                                    bound=60
                                if weights[t]+h+115>16+sum(maxdeg[i] for i in t)+bound:break
                            else:numbers[d,'nonPasch survives']+=1
    assert numbers[7,'Pasch']==numbers[7,'admitted']==3
    assert numbers[8,'Pasch']==21 and numbers[8,'admitted']==32 and numbers[8,'nonPasch embeddings']>0
    assert numbers[8,'nonPasch survives']==0
    print('low',sorted(numbers.items()),flush=True)
if __name__=='__main__':high();low()
