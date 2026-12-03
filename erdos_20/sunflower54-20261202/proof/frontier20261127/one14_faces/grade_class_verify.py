"""Independent integer verification of the grade-only row and full unlike-degree pair constraints."""
import json,sys,subprocess
from collections import Counter
from pathlib import Path
p=Path(__file__).resolve().parent;base=p/'many_high';root=p/'all_degree';store=p/'grade_class'
caps={8:288,9:359,10:442,11:533,12:636,13:741,14:854}
def grade(v):
 q=0
 for z in sorted(v):q=7*q+z-8
 return q
def run(name):
 x=json.loads((store/f'price_{name}.json').read_text());h=x['h'];ds=x['ds']+[14]*h;ns=Counter(ds);bank=root/x['bank'];rb=root/f'forward_{name}.txt'
 subprocess.run(['/tmp/sf_nov27_many_high_forward',base/f'tags_{name}.txt',rb,*map(str,ds)],check=True)
 assert rb.read_bytes()==(base/f'rows_{name}.txt').read_bytes()
 alt=bank.with_suffix('.csp')
 if not alt.exists():subprocess.run(['/tmp/sf_nov27_all_degree_csp',p.parents[1]/'frontier20261120_push/next/all_links.txt',rb,alt,*map(str,ds)],check=True)
 assert alt.read_bytes()==bank.read_bytes();slack=sum(ns[d]*v for d,v in caps.items())-12492;assert slack==x['slack']
 F={(d,w,tuple(v[:d]),tuple(v[d:])) for d,w,*v in (map(int,l.split()) for l in alt.open()) if w<=caps[d] and caps[d]-w<=slack};R=set()
 for l in rb.open():
  r=tuple(map(int,l.split()));key=grade(t//32//100 for t in r);R.add(tuple(t*2401+key for t in r))
 assert x['raw']==[len(F),len(R)]
 while True:
  n=len(F)+len(R);t={q for r in R for q in r};g={v for d,w,vv,gs in F for v in gs if v>0}&{-v for d,w,vv,gs in F for v in gs if v<0}
  F={s for s in F if set(s[2])<=t and {abs(v) for v in s[3]}<=g};t={v for d,w,vs,gs in F for v in vs};R={r for r in R if set(r)<=t}
  if n==len(F)+len(R):break
 def coarse(t):return (t//2401//32//100)*2401+t%2401
 tabs={}
 for d,w,ts,gs in F:
  key=d,tuple(sorted(coarse(t) for t in ts)),gs
  tabs[key]=max(w,tabs.get(key,0))
 F={(d,w,vs,gs) for (d,vs,gs),w in tabs.items()};R={tuple(sorted(coarse(t) for t in r)) for r in R};assert [len(F),len(R)]==x['fixed']
 missing=sorted(set(ns)-{s[0] for s in F});assert missing==x['missing']
 if missing or not R:upper=-1;req=0
 else:
  pi={int(t):v for t,v in x['pi'].items()};pp={int(g):v for g,v in x['pp'].items()};sc=x['scale'];req=12492*sc
  U={d:max(sc*w+sum(pi[t] for t in ts)+sum(pp[g] if g>0 else -pp[-g] for g in gs) for a,w,ts,gs in F if a==d) for d in ns}
  upper=sum(ns[d]*v for d,v in U.items())-56*min(sum(pi[t] for t in row) for row in R)
 assert upper==x['upper'] and req==x['required'] and (upper<req)==x['closed']
 out={'case':name,'CSP_equal':True,'direct_traces_equal':True,'fixed':x['fixed'],'upper':upper,'required':req,'closed':upper<req};(store/f'verified_{name}.json').write_text(json.dumps(out)+'\n');print(out,flush=True)
if __name__=='__main__':
 for s in sys.argv[1:]:run(s)
