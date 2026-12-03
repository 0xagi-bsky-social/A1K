"""Reconcile the interior and ambient searches on an explicitly restricted board."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import sys
from replay_max_shore import indices
from check_maxeight import parse

ROOT=Path(__file__).resolve().parent
def main(fresh=False):
    expected=indices(9,16)
    inside=parse((ROOT/'inner16_k9.log').read_text())
    assert set(inside)==expected
    todo={i for i,(_,_,cut,wit) in inside.items() if cut or wit}
    remaining=parse((ROOT/'inner16_joint9.log').read_text()+(ROOT/'inner16_joint9_last.log').read_text())
    assert remaining.keys()==todo
    assert all(cut==wit==0 for _,_,cut,wit in remaining.values())
    ten={int(a[1]):list(map(int,a[3::2])) for l in (ROOT/'board16_k10.log').read_text().splitlines() if (a:=l.split())}
    assert ten.keys()==indices(10,16)
    assert {i for i,(_,_,_,_,alive,cut) in ten.items() if alive or cut}=={11461}
    last=parse((ROOT/'board16_k10_last.log').read_text())
    assert last=={11461:(71,121587,0,0)}
    r=(ROOT/'board16_k10_tail.log').read_text().split()
    assert r[1]=='11461' and r[-3]==r[-1]=='0'
    if fresh:
        with TemporaryDirectory(prefix='sf16twenty_') as temp:
            exe=Path(temp)/'interior';ids=Path(temp)/'ids'
            run(['g++','-O3','-std=c++20','-mpopcnt',ROOT/'max_shore_clique.cpp','-o',exe],check=True)
            base=run([exe,ROOT,'9','250000','0','15000','11'],text=True,capture_output=True,check=True)
            assert parse(base.stdout)==inside
            ids.write_text(''.join(f'{i}\n' for i in sorted(todo)))
            complete=run([exe,ROOT,'9','800000','0','15000','11','-','join',ids],
                         text=True,capture_output=True,check=True)
            assert parse(complete.stdout)==remaining
            tenlast=run([exe,ROOT,'10','6000000','11461','11462','11','-','price','-','11','fast'],
                        text=True,capture_output=True,check=True)
            assert parse(tenlast.stdout)==last
            masks=Path(temp)/'masks';live=Path(temp)/'live'
            run(['g++','-O3','-std=c++20','-mpopcnt',ROOT/'max_shore.cpp','-o',masks],check=True)
            all10=run([masks,ROOT,'10','500000',live,'0','15000','cap','16'],
                      text=True,capture_output=True,check=True)
            assert all10.stdout==(ROOT/'board16_k10.log').read_text() and not live.stat().st_size
            alt=run([masks,ROOT,'10','6000000',live,'11461','11462','cap','16','joint'],
                    text=True,capture_output=True,check=True)
            assert alt.stdout==(ROOT/'board16_k10_tail.log').read_text() and not live.stat().st_size
    print('16 sites, maximum 9, classes',len(expected),'interior nodes',sum(s[1] for s in inside.values()),
          'transferred',len(todo),'ambient nodes',sum(s[1] for s in remaining.values()),'unresolved 0')
    print('16 sites, maximum 10, classes',len(ten),'first sieve nodes',sum(s[1] for s in ten.values()),
          'residual 11461 solved at',last[11461][1],'and',r[5],'nodes; no twenty-root')
if __name__=='__main__':main('--fresh' in sys.argv)
