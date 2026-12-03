"""Independent physical coverage and integer terminal checks for the restricted nineteen-shores."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys,json
from coverage import here,b18,load_catalogue
OPEN=(11,17,19,20,21,23,24,31,32,33,34,35)
def checked(k,printing=True):
    roots=load_catalogue(b18/'all_links.txt'); physical={}
    for i in OPEN:
        for l in (here/f'mate_bound_{i}.txt').open():
            s,n,u=map(int,l.split())
            if n==k and u>=19:physical[i,s]=tuple(t for t in roots[i] if not t&s)
    C=[tuple(map(int,l.split()[1:])) for l in (here/f'shapes19_{k}.txt').open()]
    keys={};counts=Counter();solved={}
    for l in (here/f'pointslices19_{k}.txt').open():
        i,s,j,n,*z=map(int,l.split())
        if i not in OPEN:continue
        sites={t for r in physical[i,s] for t in range(17) if r>>t&1};assert set(z)==sites and n==len(z)==len(sites)
        H=tuple(sorted(sum(1<<a for a,v in enumerate(z) if r>>v&1) for r in physical[i,s]))
        assert H==C[j] and (i,s) not in keys;keys[i,s]=j;counts[j]+=1
    assert keys.keys()==physical.keys()
    for j in counts:
        p=here/f'receipt_shore19_{k}_{j}.json'
        if not p.exists():continue
        data=json.loads(p.read_text())
        for name,digest in data['inputs'].items():assert sha256(Path(name).read_bytes()).hexdigest()==digest
        gen=data['generator'].split();last=data['price'].split()
        assert gen[:4]==['degree',str(k),'roots','1'] and last[-2:]==['finished_input','1'] and int(gen[-1])==int(last[1])==int(last[3])+int(last[5])
        if int(last[5])==0:solved[j]=int(gen[-1])
    if printing:print(k,len(physical),'physical cases',len(counts),'types','complete zero',sorted(solved),'physical covered',sum(counts[j] for j in solved),'full shores',sum(solved.values()),'remaining',sorted(counts.keys()-solved.keys()))
    return {key for key,j in keys.items() if j in solved}
if __name__=='__main__':
    for a in sys.argv[1:]:checked(int(a))
