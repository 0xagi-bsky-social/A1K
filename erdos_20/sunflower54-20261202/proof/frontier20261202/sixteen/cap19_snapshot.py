from check_pointed import checked,OPEN
from coverage import here
from pathlib import Path
from hashlib import sha256
import json,sys
def run(outcomes):
    selected=set()
    for k in outcomes:selected|=checked(k)
    path=here/('fixed_cap_'+'_'.join(map(str,outcomes)))
    path.mkdir(exist_ok=True)
    for i in OPEN:
        banned=set()
        if (here/f'row_bound_{i}.txt').exists():
            banned={s for l in (here/f'row_bound_{i}.txt').open() if (z:=list(map(int,l.split())))[2]<0 for s in [z[0]]}
        out=''
        for l in (here/f'mate_bound_{i}.txt').open():
            s,k,u=map(int,l.split());m=min(u,19)
            if (i,s) in selected:m=min(m,18)
            if s in banned:m=-1
            out+=f'{s} {k} {m}\n'
        f=path/f'cap_{i}.txt'
        if f.exists():assert f.read_text()==out
        else:f.write_text(out)
    return path
if __name__=='__main__':run(list(map(int,sys.argv[1:])))
