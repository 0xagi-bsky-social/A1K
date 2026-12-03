"""Independently generate the seventeen-site inventories and recost all strict no-twenty branches."""
import json,sys
from pathlib import Path
from collections import Counter
P=Path(__file__).resolve().parent;S=P.parent/'stars';sys.path.insert(0,str(S))
from independent import verify
def generate(high,k,total):
    if k==0:
        if not total:yield ()
        return
    for d in range(6,min(high,total-6*(k-1))+1):
        if d*k<total:continue
        for q in generate(d,k-1,total-d):yield (d,)+q
def main():
    profiles={tuple(a.count(d) for d in range(6,17)) for a in generate(14,17,228)}
    table=[tuple(map(int,l.split())) for l in (S/'cap14_profiles17.txt').read_text().splitlines()]
    assert set(table)==profiles and len(table)==len(profiles)==40
    tally=Counter();excluded=[]
    for i,n in enumerate(table):
        f=S/f'join_no20low17_{i}.json';rec=json.loads(f.read_text())
        assert [d for d,k in enumerate(n,6) for _ in range(k)]==rec['profile']
        if rec.get('upper')!=0:continue
        verify(f);mi=min(rec['profile']);tally[mi]+=1;excluded.append(i)
    assert len(excluded)==11
    assert all(min(d for d,k in enumerate(n,6) if k)>=9 for i,n in enumerate(table) if i not in excluded)
    print('all forty generated; strict',len(excluded),dict(tally),'indices',excluded,flush=True)
if __name__=='__main__':main()
