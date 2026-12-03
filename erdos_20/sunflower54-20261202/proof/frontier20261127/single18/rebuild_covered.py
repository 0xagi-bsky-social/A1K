from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess,sys
H=Path(__file__).resolve().parent;old=H.parent.parent/'frontier20261120_push'/'boards56'
def verification(args):
    # Acquisition runs in a clean Python interpreter because the two enumerators use the same short names.
    code=f"import sys;sys.path.insert(0,{str(old)!r});import replay_no20;print(''.join(l+'\\n' for l in replay_no20.independent_input().splitlines() if int(l.split()[0])<=15),end='')"
    with TemporaryDirectory() as td:
        d=Path(td);exe=d/'alt';cat=d/'separate.txt'
        with cat.open('w') as out:subprocess.run([sys.executable,'-c',code],check=True,stdout=out)
        subprocess.run(['g++','-O3','-std=c++20',H/'alternate_covered.cpp','-o',exe],check=True)
        from covered_links import reps
        done=set()
        for a in args:
            for _,_,edges in reps(a):
                if edges in done:continue
                done.add(edges);f=H/('covered_'+'_'.join(map(str,edges))+'.txt');o=d/'actual'
                with cat.open() as inp,o.open('w') as out:z=subprocess.run([exe,*map(str,edges)],stdin=inp,stdout=out,stderr=subprocess.PIPE,text=True,check=True)
                assert o.read_bytes()==f.read_bytes()
                print(a,edges,z.stderr.strip(),flush=True)
if __name__=='__main__':verification(list(map(int,sys.argv[1:])))
