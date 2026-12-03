"""Rebuild the small interior search on a full, independently sized ambient board."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from replay_max_shore import indices
from check_maxeight import parse
import sys

ROOT=Path(__file__).resolve().parent
def main(fresh=False):
    with TemporaryDirectory(prefix='sf_small_interior_') as tmp:
        tmp=Path(tmp);exe=tmp/'search'
        if fresh:run(['g++','-O3','-mpopcnt','-std=c++20',ROOT/'max_shore_clique.cpp','-o',exe],check=True)
        for k,budget,fast in [(9,450000,False),(10,400000,True)]:
            initial=parse((ROOT/f'eleven_site_H{k}.log').read_text())
            # The maximum link fits ten additional coordinates alongside its center.
            expected=indices(k,15)
            assert initial.keys()==expected
            todo={i for i,(_,_,cut,n) in initial.items() if cut or n}
            last=parse((ROOT/f'shore11_general{k}.log').read_text())
            assert last.keys()==todo and all(cut==n==0 for _,_,cut,n in last.values())
            if fresh:
                base=run([exe,ROOT,str(k),'80000','0','15000','10'],text=True,capture_output=True,check=True)
                assert parse(base.stdout)==initial
                ids=tmp/'ids';ids.write_text(''.join(f'{j}\n' for j in sorted(todo)))
                args=[exe,ROOT,str(k),str(budget),'0','15000','10','-','join',ids,'13']
                if fast:args.append('fast')
                result=run(args,text=True,capture_output=True,check=True)
                assert parse(result.stdout)==last
            print('interior at most 11, ambient up to 18, maximum',k,'classes',len(initial),
                  'transferred',len(last),'exterior search nodes',sum(z[1] for z in last.values()),
                  'unresolved 0')
if __name__=='__main__':main('--fresh' in sys.argv)
