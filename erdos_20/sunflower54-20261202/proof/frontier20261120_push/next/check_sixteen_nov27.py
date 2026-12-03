"""Reconstruct complete small-board root domains and fail closed on duplicate or nonzero leaves."""
from collections import Counter
from hashlib import sha256
import json
import sys
from catalogue import P,physical
from maxroot_sweep import weight

def rows(path):return [(i,r) for i,r in map(json.loads,path.open())]
def check(first,expected):
    assert len({i for i,_ in first})==len(first),'duplicate first-star outcome'
    found={i for i,r in first if r['open']==0}
    assert found==expected and len(first)==len(expected),(len(found),len(expected),sorted(expected-found))
    return dict(Counter({k:sum(r[k] for _,r in first) for k in ('alignments','pruned','leaves','colored','open')}))
def whole(d):
    req={i for i,f in enumerate(physical(d)) if max(f).bit_length()<16}
    outcomes=rows(P/f'universal_16_55_{d}_0_1.jsonl')
    print('N55 D',d,'required',len(req),'outcomes',check(outcomes,req))
def regular():
    expected={i for i,f in enumerate(physical(14)) if max(f).bit_length()<16 and weight(f)>=777}
    recorded=[item for offset in (0,1) for item in rows(P/f'maxroot_16_56_14_20_{offset}_200_2.jsonl')]
    print('N56 sixteen 14-regular required',len(expected),'outcomes',check(recorded,expected))
def source():
    expected=''.join(' '.join(map(str,(d,*f)))+'\n' for d in range(1,21) for f in physical(d))
    assert expected==(P/'all_links.txt').read_text()
    print('all physical link list matches',len(expected.splitlines()),sha256(expected.encode()).hexdigest())
    expected=''.join(' '.join(map(str,(d,*f)))+'\n' for d in range(12,21) for f in physical(d))
    assert expected==(P/'pairwide_links.txt').read_text()
    print('high-star list matches',len(expected.splitlines()),sha256(expected.encode()).hexdigest())
if __name__=='__main__':
    source()
    for a in sys.argv[1:]:
        if a=='regular':regular()
        else:whole(int(a))
