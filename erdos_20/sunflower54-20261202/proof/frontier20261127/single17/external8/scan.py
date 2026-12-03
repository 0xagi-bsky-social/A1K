"""Place a marked intersecting eight at a site external to a full seventeen-star; cover all forced exterior rows."""
from pathlib import Path
from collections import Counter
from itertools import permutations,combinations
import subprocess,sys,json
H=Path(__file__).resolve().parent;TOP=H.parents[1]/'single18';sys.path.insert(0,str(TOP))
from external_nine import charts,faces,vertices,bit,fileints,BASE
from independent import verify_prices
import efficient_prices as EP
def build():
    source=(TOP/'outer_replay.cpp').read_text().replace('fixed.size()!=18','fixed.size()!=17').replace('total>=22','total>=23')
    p=H/'trace.cpp';p.write_text(source);subprocess.run(['g++','-std=c++20','-O3',p,'-o',H/'scan'],check=True)
def generate(idx,mark,replay):
    firstfile=H.parent/f'first_{idx}.txt';orientfile=BASE/f'orient_{mark}.txt';first=fileints(firstfile);o=fileints(orientfile)
    width=7 if mark=='q' else 6;ar=charts(first,width);target=23
    sc=H/f'boards_{idx}_{width}.txt';sc.write_text(''.join(str(n)+' '+' '.join(map(str,v))+'\n' for n,v in ar))
    qs=faces(o[0],range(width));lookup={bit(z):i for i,z in enumerate(combinations(range(width),3))}
    assert set(o)=={sum(1<<lookup[bit(pi[v] for v in vertices((t,)))] for t in qs) for pi in permutations(range(width))}
    stats=Counter();certs=H/f'prices_{idx}_{mark}.jsonl';ref={}
    if replay:ref={(z['b'],z['j']):z for l in certs.open() for z in [json.loads(l)]};fout=None
    else:fout=certs.open('w')
    proc=subprocess.Popen([H/'scan',firstfile,orientfile,sc,str(width)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,text=True)
    for line in proc.stdout:
        if line.startswith('clique'):
            _,b,j=line.split();other=faces(o[int(j)],ar[int(b)][1]);assert all(f&t for f in first for t in other);stats['forced clique']+=1;continue
        b,j,upper,*tc=map(int,line.split());T=tuple(tc[::2]);cap=tuple(tc[1::2]);assert sum(cap)==upper
        n,V=ar[b];other=faces(o[j],V)
        if all(t&v for t in T for v in other):stats['eight transversal']+=1;continue
        fixed=tuple(r|1<<25 for r in first)+tuple(r|1<<26 for r in other)
        if replay:
            z=ref.pop((b,j))
            if z['kind']=='open':stats['open']+=1;continue
        else:
            pool=EP.constraints(T,cap,fixed,n)
            for v in range(n):
                Q=tuple(i for i,t in enumerate(T) if t>>v&1)
                if Q:pool[Q]=min(pool.get(Q,15),15-sum(bool(r>>v&1) for r in fixed))
            cost,den,price,_=EP.fast17.cover(pool,cap,target) or EP.fast17.tight.cert(T,cap,pool,target)
            z=dict(kind='closed' if cost<den*target else 'open',b=b,j=j,goal=target,cost=cost,den=den,prices=price if cost<den*target else [])
            print(json.dumps(z,separators=(',',':')),file=fout)
            if z['kind']=='open':stats['open']+=1;continue
        assert z['cost']<23*z['den'];verify_prices(fixed,T,cap,z,23,degree=15,disjoint_witness=True);stats['integer prices']+=1
    msg=proc.stderr.read();assert proc.wait()==0 and msg.strip()==f'boards {len(ar)} orientations {len(o)}'
    if replay:assert not ref
    else:fout.close()
    stats.update(boards=len(ar),placements=len(ar)*len(o));print(idx,mark,dict(stats),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:generate(int(sys.argv[1]),sys.argv[2],'--check' in sys.argv)
