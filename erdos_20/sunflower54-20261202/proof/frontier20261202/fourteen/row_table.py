"""Port words and literal eight exterior cells for an arbitrary maximum-fourteen center."""
from pathlib import Path
from itertools import permutations
import sys,subprocess
import numpy as np
here=Path(__file__).resolve().parent
prev=here.parents[1]/'frontier20261127';raw=prev.parent/'frontier20261120_push/next'
sys.path.insert(0,str(prev/'support26'))
from corner_support import build,d
def make(v):
    _,rows=build(55,14,9,0,v,55,True)
    g=d[rows];rows=rows[(g.min(1)>=9)&(g.max(1)==14)]
    r=here/f'rows{v}.bin';c=here/f'cells{v}.bin';rows.astype('<u2').tofile(r)
    subprocess.run([here/'row_traces','55',raw/'tokens.txt',r,c],check=True)
    cells=np.fromfile(c,dtype='uint8').reshape(-1,16).astype('int16')
    degree=np.stack([cells[:,[j for j in range(16) if j>>k&1]].sum(1) for k in range(4)],axis=1)
    data=[]
    for x in range(4):
        c1=cells[degree[:,x]==14]
        for order in permutations(j for j in range(4) if x!=j):
            tags=[c1[:,(1<<x)|(1<<y)]+4*c1[:,15^(1<<y)] for y in order]
            ext=[c1[:,sum((m>>k&1)<<y for k,y in enumerate(order))] for m in range(8)]
            data.append(np.stack(tags+ext,axis=1))
    bank=np.unique(np.concatenate(data),axis=0)
    np.savetxt(here/f'anchor{v}.txt',bank,fmt='%d')
    print('board',v,'maximum 14 compatible rows',len(rows),'literal center projections',len(bank),flush=True)
if __name__=='__main__':
    for x in sys.argv[1:]:make(int(x))
