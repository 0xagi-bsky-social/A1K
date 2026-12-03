"""Replay independently reconstructed stars, opposite rows, and every signed inequality using integers only."""
import json,sys,subprocess,tempfile
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent
base=json.loads((p/'h62/h61_five_verified.json').read_text())['maximum_outside_one_by_order']
U={9:359,10:442,11:533,12:636,13:741,14:858}
def test(mode):
 if mode in ('6a','6b'):h=6;idx=('6a','6b').index(mode)
 else:h=int(mode[0]);idx=int(mode[1:])
 ordinary=base[str(h)]['survives'][idx];ns=Counter(ordinary+[14]*h);gap=sum(U[g]*c for g,c in ns.items())-12480
 source=p.parents[1]/'frontier20261120_push/next/all_links.txt';a=p/f'h62/nines_{mode}_rebuilt.txt';b=p/f'h62/nines_rows_{mode}.txt'
 if not a.exists():subprocess.run(['/tmp/sf_nov27_nines_star_replay',source,a,str(h),str(ns[9]),str(gap),str(int(mode!='6a'))],check=True)
 assert a.read_bytes()==(p/f'h62/nines_{mode}.txt').read_bytes()
 if not b.exists():subprocess.run(['/tmp/sf_nov27_nines_opposite',a,b,*map(str,ordinary+[14]*h)],check=True)
 doc=json.loads((p/f'h62/nines_{mode}_price.json').read_text())
 F={(d,w,tuple(t)) for d,w,*t in (map(int,l.split()) for l in a.open())};R={tuple(map(int,l.split())) for l in b.open()}
 assert [len(F),len(R)]==doc['raw'],([len(F),len(R)],doc['raw'])
 while True:
  na=len(F)+len(R);rs=set().union(*(set(x) for x in R));F={x for x in F if not(set(x[2])-rs)};fs=set().union(*(set(x[2]) for x in F));R={x for x in R if not(set(x)-fs)}
  if na==len(F)+len(R):break
 assert [len(F),len(R)]==doc['survives']
 if doc.get('absent'):
  missing=sorted(set(ns)-{v[0] for v in F});assert (missing or not R) and missing==doc['missing']
  out={'mode':mode,'raw':doc['raw'],'survives':doc['survives'],'missing':missing,'closed':True}
  (p/f'h62/nines_{mode}_verified.json').write_text(json.dumps(out)+'\n');print(out,flush=True);return
 prices={int(t):v for t,v in doc['pi'].items()};ss=doc['scale'];B={d:max(w*ss+sum(prices[t] for t in ts) for g,w,ts in F if g==d) for d in ns}
 lo=min(sum(prices[t] for t in row) for row in R);upper=sum(B[d]*ns[d] for d in ns)-56*lo
 assert upper==doc['upper'] and doc['required']==12480*ss and doc['closed']==(upper<12480*ss)
 out={'mode':mode,'raw':doc['raw'],'survives':doc['survives'],'physical_bank_equal':True,'opposite_rows_equal_counts':True,'upper':upper,'required':12480*ss,'closed':doc['closed']}
 (p/f'h62/nines_{mode}_verified.json').write_text(json.dumps(out)+'\n');print(out,flush=True)
if __name__=='__main__':
 for mode in sys.argv[1:]:test(mode)
