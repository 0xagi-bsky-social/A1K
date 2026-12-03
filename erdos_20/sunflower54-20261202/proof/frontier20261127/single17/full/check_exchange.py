"""For every stored exchange, reconstruct literal triples with fresh labels and test every three-member subfamily directly."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from exchange import H,catalogue
def main():
    alltypes=[]
    for a in range(11):
        F=tuple(map(int,(H.parent/f'first_{a}.txt').read_text().split()))
        chosen=catalogue(F,2);records=[];count=Counter()
        for S,(gain,old) in chosen.items():
            filled=[m|sum(1<<(16+3*i+j) for j in range(3-m.bit_count())) for i,m in enumerate(S)]
            fam=[r for i,r in enumerate(F) if i not in old]+filled
            assert len(fam)==len(set(fam))==17+gain and all(r.bit_count()==3 for r in fam)
            for r,s,t in combinations(fam,3):assert ((r^s)&t) or ((s^t)&r) or ((r^t)&s)
            records.append(dict(traces=S,dropped=old,gain=gain));count[gain]+=1
        alltypes.append(records);print(a,dict(count))
    (H/'exchanges.json').write_text(json.dumps(alltypes,separators=(',',':'))+'\n')
if __name__=='__main__':main()
