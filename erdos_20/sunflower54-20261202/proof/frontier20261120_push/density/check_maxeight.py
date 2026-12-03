"""Verify coverage, complete/unfinished status, and degree-profile transfer for max eight."""
from pathlib import Path
import json
from tempfile import TemporaryDirectory
from subprocess import run
import sys

ROOT=Path(__file__).resolve().parent

def parse(text):
    result={}
    for line in text.splitlines():
        i,pool,nodes,cut,n,*rows=map(int,line.split())
        assert i not in result and len(rows)==n
        result[i]=(pool,nodes,cut,n)
    return result

def main(rebuild=False):
    records=json.loads((ROOT/'shore_ports_8.json').read_text())
    profile=''.join(' '.join(str(t) for t in (g,*ns))+'\n' for g,ns,status,_ in records if status=='open')
    assert profile==(ROOT/'shore8_profiles.txt').read_text()
    assert set(int(a.split()[0]) for a in profile.splitlines())=={11,12,13}
    source=[tuple(map(int,l.split())) for l in (ROOT/'all_low_8.txt').read_text().splitlines()]
    ids={i for i,f in enumerate(source) if max(f).bit_length()<=13}
    first=parse((ROOT/'max8_inner.log').read_text())
    assert first.keys()==ids
    open0={i for i,(_,_,cut,n) in first.items() if cut or n}
    necessary={i for i in open0 if max(source[i]).bit_length()<=12}
    tail=parse((ROOT/'max8_inner_tail.log').read_text()+(ROOT/'max8_inner_last.log').read_text())
    assert tail.keys()==necessary and all(cut==n==0 for _,_,cut,n in tail.values())
    if rebuild:
        with TemporaryDirectory(prefix='sf_maxeight_') as temp:
            exe=Path(temp)/'interior'
            run(['g++','-O3','-mpopcnt','-std=c++20',str(ROOT/'max_shore_clique.cpp'),'-o',exe],check=True)
            head=run([exe,ROOT,'8','2000000'],capture_output=True,text=True,check=True)
            assert parse(head.stdout)==first
            for i in sorted(necessary):
                small=run([exe,ROOT,'8','20000000',str(i),str(i+1),'12',ROOT/'shore8_profiles.txt'],
                          capture_output=True,text=True,check=True)
                assert parse(small.stdout)=={i:tail[i]}
    print('eight-link classes',len(ids),'first-pass nodes',sum(x[1] for x in first.values()),
          'carried',len(open0),'second-pass nodes',sum(x[1] for x in tail.values()),'unresolved 0')

if __name__=='__main__':
    main('--fresh' in sys.argv)
