"""Verify literal trace reconstruction, orbit cover, transversal certificates and exact integer costs."""
from external_nine import H,BASE,charts,faces,fileints,vertices,bit
from independent import verify_prices
from itertools import combinations,permutations
from collections import Counter
from tempfile import TemporaryDirectory
from pathlib import Path
import math,sys,json,subprocess
OLD=H.parent.parent/'frontier20261120_push'/'boards56'
def verify(a,mark,exe):
    width=7 if mark=='q' else 6;first=fileints(BASE/f'first_{a}.txt');orient=fileints(BASE/f'orient_{mark}.txt')
    q0=faces(orient[0],range(width));lookup={bit(z):j for j,z in enumerate(combinations(range(width),3))}
    def perm(r,pi):return bit(pi[i] for i in vertices((r,)))
    assert set(orient)=={sum(1<<lookup[perm(r,pi)] for r in q0) for pi in permutations(range(width))}
    D=H/(f'root_{a}' if mark=='9' else f'root_{a}_{mark}');ch=charts(first,width)
    which={(z['b'],z['j']):z for l in (D/'prices.jsonl').read_text().splitlines() for z in [json.loads(l)]}
    inputs={(b,j):dict(zip(tc[::2],tc[1::2])) for line in (D/'candidates.txt').read_text().splitlines() for b,j,u,*tc in [list(map(int,line.split()))]}
    assert len(inputs)==len(which);st=Counter()
    with TemporaryDirectory() as td:
        t=Path(td);(t/'boards').write_text(''.join(str(n)+' '+' '.join(map(str,s))+'\n' for n,s in ch))
        p=subprocess.run([exe,BASE/f'first_{a}.txt',BASE/f'orient_{mark}.txt',t/'boards',str(width)],capture_output=True,text=True,check=True)
        assert p.stderr.strip()==f'boards {len(ch)} orientations {len(orient)}'
        for l in p.stdout.splitlines():
            if l.startswith('clique'):
                _,b,j=l.split();n,q=ch[int(b)];other=faces(orient[int(j)],q);assert all(r&s for r in first for s in other);st['forced clique']+=1;continue
            b,j,total,*tc=map(int,l.split());n,q=ch[b];other=faces(orient[j],q);t0=list(zip(tc[::2],tc[1::2]));T=[t for t,c in t0];caps=[c for t,c in t0]
            assert dict(t0)==inputs.pop((b,j)) and sum(caps)==total and T==sorted(T)
            z=which.pop((b,j))
            if z['kind']=='eight':
                keep=tuple(r for i,r in enumerate(other) if mark!='9' or i!=z['omit'])
                assert len(keep)==8 and all(t&r for t in T for r in keep)
                assert all(r&s for r,s in combinations(keep,2)) and len(set(keep))==8
            elif z['kind']=='price':
                fixed=[r|1<<25 for r in first]+[r|1<<26 for r in other]
                verify_prices(fixed,T,caps,{**z,'goal':22},22,degree=15,disjoint_witness=True)
            else:assert z['kind']=='open' and z['cost']>=22*z['den']
            st[z['kind']]+=1
    assert not inputs and not which
    print(a,mark,'boards',len(ch),'layouts',len(ch)*len(orient),dict(st),flush=True)
if __name__=='__main__':
    with TemporaryDirectory() as td:
        exe=Path(td)/'outer';subprocess.run(['g++','-O3','-std=c++20',H/'outer_replay.cpp','-o',exe],check=True)
        for tok in sys.argv[1:]:a,*m=tok.split(',');verify(int(a),(m or ['9'])[0],exe)
