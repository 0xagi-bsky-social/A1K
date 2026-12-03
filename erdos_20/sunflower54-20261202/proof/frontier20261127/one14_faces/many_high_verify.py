"""Recompute physical links independently and generate actual trace rows from all ten cells."""
from pathlib import Path
from collections import Counter
import subprocess,json,sys
p=Path(__file__).resolve().parent;folder=p/'many_high';src=p.parents[1]/'frontier20261120_push/next/all_links.txt';caps={8:288,9:359,10:442,11:533,12:636,13:741,14:858}
def run(name):
 f=folder/f'price_{name}.json'
 if not f.exists():return
 a=json.loads(f.read_text());h=a['h'];k=a['k'];ns=Counter(a['ds']+[14]*h);gap=(a['slack']+7)//8*8
 bank=folder/a['bank'];alt=bank.with_suffix('.replay')
 if not alt.exists():subprocess.run(['/tmp/sf_nov27_many_high_graph_replay',src,alt,str(h),str(k),str(gap),'1'],check=True)
 assert bank.read_bytes()==alt.read_bytes()
 F={(d,w,tuple(v[:d]),tuple(v[d:])) for d,w,*v in (map(int,l.split()) for l in alt.open()) if d in ns and caps[d]-w<=a['slack']}
 tv=sorted({v for d,w,tt,gg in F for v in tt});tags=folder/f'tags_{name}.txt';assert '0 0 '+' '.join(map(str,tv))+'\n'==tags.read_text()
 altrows=folder/f'forward_{name}.txt';subprocess.run(['/tmp/sf_nov27_many_high_forward',tags,altrows,*map(str,a['ds']+[14]*h)],check=True)
 assert altrows.read_bytes()==(folder/f'rows_{name}.txt').read_bytes()
 R={tuple(map(int,l.split())) for l in altrows.open()};assert [len(F),len(R)]==a['raw']
 while True:
  n=len(R)+len(F);g0={g for d,w,t,gs in F if d<=9 for g in gs};g1={g for d,w,t,gs in F if d>9 for g in gs};ts=set().union(*(set(r) for r in R));F={s for s in F if set(s[3])<=g0&g1 and set(s[2])<=ts};ts={t for d,w,v,gs in F for t in v};R={r for r in R if set(r)<=ts}
  if n==len(R)+len(F):break
 assert [len(F),len(R)]==a['fixed'];missing=sorted(set(ns)-{s[0] for s in F});assert missing==a['missing']
 if missing or not R:upper=-1;req=0
 else:
  pi={int(t):v for t,v in a['pi'].items()};pp={int(g):v for g,v in a['pp'].items()};W=a['scale'];req=W*12480
  mx={d:max(w*W+sum(pi[t] for t in ts)+(1 if d<=9 else -1)*sum(pp[g] for g in gs) for x,w,ts,gs in F if x==d) for d in ns};floor=min(sum(pi[t] for t in row) for row in R)
  upper=sum(ns[d]*v for d,v in mx.items())-56*floor
 assert upper==a['upper'] and req==a['required'] and (upper<req)==a['closed']
 receipt={'case':name,'star_table_equal':True,'row_table_equal':True,'upper':upper,'required':req,'closed':upper<req};(folder/f'verified_{name}.json').write_text(json.dumps(receipt)+'\n');print(receipt,flush=True)
if __name__=='__main__':
 for name in sys.argv[1:]:run(name)
