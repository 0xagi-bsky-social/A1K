"""Literal verification of the prescribed-neighborhood cases, independent of site canonization."""
from pathlib import Path
from collections import Counter
from coverage import here,load_catalogue,b18
import hashlib,json,sys

def check(k):
    roots=load_catalogue(b18/'all_links.txt')
    inventory=json.loads((here/'order55_inventory.json').read_text());remaining=set(inventory['remaining_roots'])
    physical={}
    for i,K in enumerate(roots):
        for line in (here/f'mate_bound_{i}.txt').open():
            s,n,u=map(int,line.split())
            if u==20 and n==k:physical[i,s]=tuple(t for t in K if not t&s)
    shape=here/f'shapes{k}.txt';catalog=[tuple(map(int,line.split()[1:])) for line in shape.open()]
    slots={};seen=Counter()
    for line in (here/f'pointslices{k}.txt').open():
        i,s,j,n,*v=map(int,line.split());assert (i,s) not in slots
        H=physical[i,s];assert len(H)==k and len(v)==n==len(set(v))
        sites={x for x in range(17) if any(t>>x&1 for t in H)};assert set(v)==sites
        ren={x:1<<m for m,x in enumerate(v)}
        assert tuple(sorted(sum(val for x,val in ren.items() if t>>x&1) for t in H))==catalog[j]
        slots[i,s]=j
        if i in remaining:seen[j]+=1
    assert set(physical)==set(slots)
    zero={};stats={}
    for j in range(len(catalog)):
        p=here/f'slices{k}_{j}.json'
        if not p.exists():continue
        z=json.loads(p.read_text());assert z['degree']==k and z['shape_id']==j
        for name,h in z['source'].items():assert hashlib.sha256(Path(name).read_bytes()).hexdigest()==h
        gr=z['generator'].split();base=z['general_price'].split();second=z['row_price'].split()
        assert gr[:4]==['degree',str(k),'roots','1'] and gr[-2]=='witnesses'
        assert int(gr[-1])==int(base[1])==int(base[3])+int(base[5])
        assert base[-2:]==['finished_input','1'] and second[-2:]==['finished_input','1']
        assert int(base[5])==int(second[1])==int(second[3])+int(second[5])
        report=here/f'slices{k}_{j}.out';assert hashlib.sha256(report.read_bytes()).hexdigest()==z['sha_streams'][2]
        assert report.read_text().splitlines()[-1]==z['row_price']
        if int(second[5])==0:zero[j]=int(gr[-1])
        stats[j]=int(gr[-1])
    unsolved={j:n for j,n in seen.items() if j not in zero}
    print('degree',k,'all physical positions',len(physical),'all types',len(catalog),'unclosed root positions',sum(seen.values()),
          'zero types',sorted(zero),'unclosed root positions excluded',sum(n for j,n in seen.items() if j in zero),
          'required zero completions verified',sum(zero[j] for j in seen if j in zero),'missing needed types',unsolved)
if __name__=='__main__':
    for k in sys.argv[1:]:check(int(k))
