"""Independent literal labeling of the 17 ordinary points in the last high-multiplicity root."""
import sys
from array import array
from collections import Counter,defaultdict
from itertools import permutations,combinations
from pathlib import Path
base=Path(__file__).resolve().parent;old=base.parents[1]/'frontier20261120_push/next'
toks=[tuple(map(int,l.split())) for l in (old/'tokens.txt').open()]
K=list(map(int,(base/'roots56.txt').read_text().splitlines()[0].split()))[2::8]
Ktok=list(map(int,(base/'roots56.txt').read_text().splitlines()[0].split()))[3::8]
rinfo=[];table=defaultdict(set);wanted=set(Ktok)
rfile=base.parent/'triple_moments/rows_56_16_18.bin'
v=array('H');v.frombytes(rfile.read_bytes());assert sys.byteorder=='little'
for i in range(0,len(v),4):
    ts=v[i:i+4];peak=[t for t in ts if toks[t][0]==16]
    if len(peak)!=1 or peak[0] not in wanted:continue
    others=[toks[t][0] for t in ts if t!=peak[0]]
    for t in permutations(others):table[peak[0]].add(t)
for i,k in enumerate(K):rinfo.append((tuple(x for x in range(17) if k>>x&1),table[Ktok[i]]))
def search(hist):
    grades=sorted(set(hist));sup=Counter(hist);tasks=[]
    for e,opts in rinfo:
        choices=[x for x in opts if all(sup[t]>=a for t,a in Counter(x).items())]
        tasks.append((e,choices))
    status=Counter()
    def visit(used):
        status['nodes']+=1
        if len(used)==17:status['complete']+=1;return
        dom=[set(t for t in grades if sup[t]) for i in range(17)]
        for j,t in used.items():dom[j]={t}
        for e,opts in tasks:
            allow=[x for x in opts if all(z in dom[j] for j,z in zip(e,x))]
            if not allow:return
            for a,j in enumerate(e):dom[j]&={x[a] for x in allow}
        for z in grades:
            if sum(k not in used and z in ds for k,ds in enumerate(dom))<sup[z]:return
        j=min((k for k in range(17) if k not in used),key=lambda k:(len(dom[k]),-sum(k in e for e,_ in tasks)))
        for z in dom[j]:
            if sup[z]:
                sup[z]-=1;visit({**used,j:z});sup[z]+=1
    visit({})
    print('ordinary degrees',sorted(hist),'search',dict(status),flush=True)
for a in ([8]*6+[12,13]+[15]*9,[8]*5+[9,12,12]+[15]*9):search(a)
