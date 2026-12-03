"""Generate full local projections at the completely anchored exterior sites in the t=5 cases."""
import json,sys
from subprocess import run
from narrow_price import P,system
from pair_counts import search
v,k=map(int,sys.argv[2:4]) if len(sys.argv)>3 else (7,5)
folder=P/('cps_20_7_5' if (v,k)==(7,5) else f'pointpoly_{v}_{k}');folder.mkdir(exist_ok=True)
models=[P.parent/('density' if d<10 else 'stars')/((f'all_low_{d}' if d<10 else f'eligible_{d}')+'.txt') for d in range(6,17)]
for i,(H,ds,(d,w,b)) in enumerate(json.loads((P/f'fullcaps_20_{v}_{k}.json').read_text())):
 if b<(37-k)*d:continue
 ts,cs=system(v,H,k,k<=5)
 for p,ub in enumerate(ds):cs.append(([j for j,u in enumerate(ts) if u>>p&1],ub-sum(h>>p&1 for h in H)))
 out=folder/f'{i}.in'
 if not out.exists():
  with out.open('w')as f:
   res=search(v,H,ts,cs,37-k,with_fibers=True,export=f)
   if res is not None:f.write('0 1 0 0\n')
 fname=folder/f'{i}.tables'
 if fname.exists():continue
 raw=' '.join(map(str,[v,len(H),len(ts),*H,*ts]))+'\n'
 ret=run([sys.argv[1],*map(str,models)],input=raw,text=True,capture_output=True,check=True)
 fname.write_text(ret.stdout)
 print(i,len(ts),ret.stderr.splitlines(),flush=True)
