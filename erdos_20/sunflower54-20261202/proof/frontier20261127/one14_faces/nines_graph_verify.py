"""Verify every signed price after cross-pair class conservation and physical recomputation."""
import json,subprocess,sys
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent;base=json.loads((p/'h62/h61_five_verified.json').read_text())['maximum_outside_one_by_order'];U={9:359,10:442,11:533,12:636,13:741,14:858}
for mode in sys.argv[1:]:
 h,idx=map(int,mode);ls=base[str(h)]['survives'][idx];ns=Counter(ls+[14]*h);gap=sum(U[d]*a for d,a in ns.items())-12480
 f=p/f'h62/nines_graph_{mode}.txt';out=p/f'h62/nines_graph_{mode}_rebuilt.txt'
 subprocess.run(['/tmp/sf_nov27_nines_graph_replay',p.parents[1]/'frontier20261120_push/next/all_links.txt',out,str(h),str(ns[9]),str(gap),'1'],check=True)
 assert f.read_bytes()==out.read_bytes();F={(d,w,tuple(v[:d]),tuple(v[d:])) for d,w,*v in (map(int,l.split()) for l in out.open())}
 x=json.loads((p/f'h62/nines_graph_{mode}_price.json').read_text());R={tuple(map(int,l.split())) for l in (p/f'h62/nines_rows_{mode}.txt').open()}
 assert [len(F),len(R)]==x['raw']
 while True:
  num=len(F)+len(R);v={a for d,w,t,gs in F if d==9 for a in gs} & {a for d,w,t,gs in F if d!=9 for a in gs}
  t=set().union(*(set(r) for r in R));F={f for f in F if set(f[2])<=t and set(f[3])<=v};t=set().union(*(set(f[2]) for f in F));R={r for r in R if set(r)<=t}
  if num==len(F)+len(R):break
 assert [len(F),len(R)]==x['kept'];m=sorted(set(ns)-{s[0] for s in F});assert m==x['missing']
 if m or not R:upper=-1;need=0
 else:
  pi={int(t):v for t,v in x['pi'].items()};pp={int(t):v for t,v in x['pp'].items()};sc=x['scale']
  B={d:max(w*sc+sum(pi[t] for t in ts)+(1 if d==9 else -1)*sum(pp[v] for v in gs) for deg,w,ts,gs in F if deg==d) for d in ns}
  lower=min(sum(pi[t] for t in row) for row in R);upper=sum(B[d]*m for d,m in ns.items())-56*lower;need=12480*sc
 assert upper==x['upper'] and need==x['req'] and (upper<need)==x['closed']
 receipt={'case':mode,'certified':x['closed'],'raw':x['raw'],'fixed':x['kept'],'missing':m,'upper':upper,'required':need};print(receipt,flush=True);(p/f'h62/nines_graph_{mode}_verified.json').write_text(json.dumps(receipt)+'\n')
