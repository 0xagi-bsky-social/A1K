"""Match all 637 primary and alternate projections, then all 45,380 independent prices."""
from pathlib import Path
from collections import Counter
from math import comb
H=Path(__file__).resolve().parent
def run():
    stats=Counter()
    for a in range(37):
        for b in range(max(2,a) if 2<=a<=27 else 2,28):
            s=(H/f'batch_{a}_{b}.log').read_text().splitlines();q=s[-1].split()
            assert q[0]=='summary' and int(q[13])==0
            r=list(map(int,(H/f'multiverify_{a}_{b}.log').read_text().split()))
            assert list(map(int,[q[j] for j in [2,3,5,7,9,11,15]]))==r
            stats['pairs']+=1;stats['layouts']+=r[3];stats['traces']+=r[4];stats['exceptions']+=int(q[17])
            assert q[16]=='open23' and int(q[17])==len(s)-1
            if len(s)==1:continue
            d=H/'outside_models'/f'{a}_{b}';l=(d/'checks.log').read_text().splitlines()[-1].split()
            assert int(l[8])==len(s)-1 and int(l[10])==int(l[8]) and int(l[12])==0
            old=list(map(int,(d/'board_numbers').read_text().split()))
            subset=[]
            for line in (d/'results.log').read_text().splitlines()[:-1]:
                _,n,i,j,v=line.split();subset.append((old[int(n)],int(i),int(j),int(v)-32))
            assert subset==[tuple(map(int,line.split()[1:])) for line in s[:-1]]
            stats['priced_pairs']+=1;stats['integer']+=int(l[10])
    assert stats['pairs']==637 and stats['exceptions']==stats['integer']==45380
    print(dict(stats))
    print('At least one of the 26 physical 16-link types 2 through 27 excludes a second noncooccurring degree-sixteen point at order 55 and above.')
if __name__=='__main__':run()
