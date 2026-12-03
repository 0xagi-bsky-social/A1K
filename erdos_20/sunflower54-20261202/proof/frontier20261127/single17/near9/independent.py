"""Rebuild all adjacent p-free-nine geometry and trace capacities separately in C++, and re-evaluate every saved integer price."""
from collections import Counter
from pathlib import Path
from itertools import combinations,permutations
import ast,json,subprocess,sys
H=Path(__file__).resolve().parent;E=H.parent/'near8'
sys.path.insert(0,str(E))
from run import geometry,faces,fileints,BASE,bit,vertices,verify_prices
def audit(a):
    first=fileints(H.parent/f'first_{a}.txt');orient=BASE/'orient_9.txt';designs=fileints(orient)
    records={tuple(z['key']):z for line in (H/f'adjacent_pure9_{a}.jsonl').read_text().splitlines() for z in [json.loads(line)]};stat=Counter()
    template=faces(designs[0],range(6))
    assert all(not all((t&r)!=(t&s) or (t&r)!=(r&s) for r,s in combinations(template,2)) for l in (1,2) for vs in combinations(range(6),l) for t in [bit(vs)])
    lookup={bit(z):i for i,z in enumerate(combinations(range(6),3))}
    assert set(designs)=={sum(1<<lookup[bit(pi[i] for i in vertices((t,)))] for t in template) for pi in permutations(range(6))}
    folder=H/'replay_inputs';folder.mkdir(exist_ok=True)
    for q,shared,one,boards in geometry(first,6,0):
        root=folder/f'{a}_{q}';fa=root.with_suffix('.p');fb=root.with_suffix('.shared');sc=root.with_suffix('.boards')
        fa.write_text(' '.join(map(str,one))+'\n');fb.write_text(' '.join(map(str,shared))+'\n');sc.write_text(''.join(str(n)+' '+' '.join(map(str,v))+'\n' for n,v in boards))
        goal=23+len(shared);proc=subprocess.Popen([E/'scan',fa,orient,sc,'6',fb,'15',str(goal)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
        for line in proc.stdout:
            v=line.split();clique=v[0]=='clique';b,j=map(int,v[1:3] if clique else v[:2]);other=faces(designs[j],boards[b][1])
            if clique:assert all(r&s for s in other for r in one);stat['clique']+=1;continue
            data=list(map(int,v[2:]));T=tuple(data[1::2]);cap=tuple(data[2::2]);assert sum(cap)==data[0]>=goal
            if sum(any(not(t&r) for t in T) for r in other)<=1:stat['eight']+=1;continue
            z=records.pop((q,b,j));assert z['goal']==goal
            fixed=tuple(r|1<<25 for r in one)+tuple(r|3<<25 for r in shared)+tuple(r|1<<26 for r in other)
            if z['cost']>=z['den']*goal:stat['open']+=1
            else:verify_prices(fixed,T,cap,z,goal,degree=15,disjoint_witness=True);stat['price']+=1
        msg=proc.stderr.read();assert proc.wait()==0 and msg.strip()==f'boards {len(boards)} orientations {len(designs)}'
        stat['q-roles']+=1;stat['boards']+=len(boards);stat['layouts']+=len(boards)*len(designs)
    assert not records and not stat['open']
    raw={int(l.split(' ',1)[0]):ast.literal_eval(l.split(' ',1)[1]) for l in (H/'all.log').read_text().splitlines()}
    assert raw[a]==dict(stat);print(a,dict(stat),flush=True)
if __name__=='__main__':
    for a in map(int,sys.argv[1:]):audit(a)
