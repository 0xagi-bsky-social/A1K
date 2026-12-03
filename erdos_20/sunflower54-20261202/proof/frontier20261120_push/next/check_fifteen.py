"""Reconcile all physical first stars with exact zero outcomes and replay a different second-site choice."""
from catalogue import P,physical
from subprocess import run
from pathlib import Path
from collections import Counter
import json,sys
def read():
    from collections import defaultdict
    keep=defaultdict(list)
    literal=[' '.join(map(str,(d,*f))) for d in range(14,21) for f in physical(d)]
    assert (P/'pair15_links.txt').read_text().splitlines()==literal
    for d in range(15,21):
        for f in P.glob(f'pair15_55_{d}_*.jsonl'):
            for line in f.read_text().splitlines():
                i,r=json.loads(line)
                if r['open']==0:keep[d,i].append(('basic',r))
        for f in P.glob(f'canonical_15_55_{d}_*.json'):
            i=int(f.stem.split('_')[-1]);r=json.loads(f.read_text())
            if r['open']==0:keep[d,i].append(('canonical',r))
    expected={(d,i) for d in range(15,21) for i,f in enumerate(physical(d)) if max(f).bit_length()<15}
    assert not keep.keys()-expected
    return expected,keep
def summary():
    expected,keep=read()
    print('physical roots',len(expected),'covered',len(keep),'missing',sorted(expected-keep.keys()))
    assert expected==set(keep)
    count=Counter();tags=Counter()
    for k,rs in sorted(keep.items()):
        assert len({r['alignments'] for _,r in rs})==1
        t,r=sorted(rs,key=lambda q:q[0]!='canonical')[0];tags[t]+=1
        assert r['alignments']>0
        for key in ('alignments','pruned','leaves','colored','open'):count[key]+=r[key]
    print('source selections',dict(tags),'first-pass counts',dict(count))
def replay(exe,part,nparts):
    expected,keep=read()
    log=P/f'pair15_replay_{part}_{nparts}.jsonl'
    done=dict(map(json.loads,log.open())) if log.exists() else {}
    for idx,(d,i) in enumerate(sorted(expected)):
        if idx%nparts!=part or idx in done:continue
        lines=run([exe,'55',str(d),str(i),'-1'],cwd=P,text=True,capture_output=True,check=True).stdout.splitlines()
        a=lines[-1].split();assert a[:5]==['result','55',str(d),str(i),'-1']
        r={a[k]:int(a[k+1]) for k in (5,7,9,11,13,15)}
        assert not r['open'] and len(lines)==1,(d,i,r)
        with log.open('a') as out:print(json.dumps([idx,[d,i,r]]),file=out)
        print(d,i,r,flush=True)
def verify():
    expected,keep=read()
    combined={}
    for f in P.glob('pair15_replay_*_*.jsonl'):
        for a,(d,i,r) in map(json.loads,f.open()):
            assert a==sorted(expected).index((d,i)) and r['open']==0
            combined[d,i]=r
    print('replay coverage',len(combined),'required',len(expected),'missing',sorted(expected-combined.keys()))
    assert expected==combined.keys()
    print('independent label selection outcomes',dict(Counter({k:sum(r[k] for r in combined.values()) for k in ('alignments','pruned','leaves','colored','open')})))
if __name__=='__main__':
    if sys.argv[1]=='summary':summary()
    elif sys.argv[1]=='verify':verify()
    else:replay(sys.argv[2],int(sys.argv[3]),int(sys.argv[4]))
