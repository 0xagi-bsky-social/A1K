"""Apply already certified bounds on multiplicities of coincident maxima to the physical row table."""
from pathlib import Path
from itertools import combinations
import numpy as np
p=Path(__file__).resolve().parent
path=p.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin'
C=np.fromfile(path,dtype='uint8').reshape(-1,16)
D=np.column_stack([C[:,[(m>>j)&1==1 for m in range(16)]].sum(1) for j in range(4)])
for cap in (5,4,3):
 keep=np.ones(len(C),dtype=bool)
 for i,j in combinations(range(4),2):
  b=(1<<i)|(1<<j);v=C[:,[(m&b)==b for m in range(16)]].sum(1)
  keep&=(D[:,i]!=15)|(D[:,j]!=15)|(v<=cap)
 out=p/f'cells15_peakcap{cap}.bin';C[keep].tofile(out)
 print('maximum pair codegree',cap,'dictionary rows',int(keep.sum()),'eights rows',int(np.sum((D.min(1)==8)&keep)),flush=True)
