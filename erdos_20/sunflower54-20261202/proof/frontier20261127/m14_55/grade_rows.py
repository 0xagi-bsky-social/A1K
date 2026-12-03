"""Emit each possible corner with the grade multiset of the entire row."""
from collections import Counter
from pathlib import Path
import sys
from sector import domain,d,score,singleton,p
board=int(sys.argv[1]);ns=Counter(map(int,sys.argv[2:]));directory=p/'grade';directory.mkdir(exist_ok=True)
name='_'.join(map(str,[board,*sorted(ns.elements())]));f=directory/(name+'.rows')
def run():
 if f.exists():return
 _,R=domain(board);available=set()
 for ids in R:
  ds=tuple(sorted(d[ids]));ct=Counter(ds)
  if any(z>ns[x] for x,z in ct.items()):continue
  word=sum(int(t)<<(4*i) for i,t in enumerate(ds))
  t=tuple(sorted((((int(d[k])*100+int(score[k]))*16+int(singleton[k]))<<16)|word for k in ids))
  available.add(t)
 with f.open('w') as out:
  for t in sorted(available):print(*t,file=out)
 print('rows',name,len(available),flush=True)
if __name__=='__main__':run()
