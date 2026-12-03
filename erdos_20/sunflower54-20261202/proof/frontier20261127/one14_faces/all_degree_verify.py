"""Reconstruct all fully degree-labelled stars by a table constraint search and use integer prices."""
import json,sys,subprocess
from pathlib import Path
from collections import Counter
p=Path(__file__).resolve().parent;root=p/'all_degree';base=p/'many_high'
def grade(v):
 q=0
 for z in sorted(v):q=7*q+z-8
 return q
for name in sys.argv[1:]:
 f=root/f'price_{name}.json';x=json.loads(f.read_text());h=x['h'];ds=x['ds']+[14]*h;ns=Counter(ds);bank=root/x['bank'];rb=root/f'forward_{name}.txt';tag=base/f'tags_{name}.txt'
 subprocess.run(['/tmp/sf_nov27_many_high_forward',tag,rb,*map(str,ds)],check=True);assert rb.read_bytes()==(base/f'rows_{name}.txt').read_bytes()
 alt=bank.with_suffix('.csp');subprocess.run(['/tmp/sf_nov27_all_degree_csp',p.parents[1]/'frontier20261120_push/next/all_links.txt',rb,alt,*map(str,ds)],check=True);assert alt.read_bytes()==bank.read_bytes()
 F={(d,w,tuple(v[:d]),tuple(v[d:])) for d,w,*v in (map(int,l.split()) for l in alt.open())};R=set()
 for l in rb.open():
  row=tuple(map(int,l.split()));g=grade(a//32//100 for a in row);R.add(tuple(a*2401+g for a in row))
 assert x['raw']==[len(F),len(R)]
 while True:
  n=len(F)+len(R);t={q for row in R for q in row};q={g for d,w,vs,gs in F for g in gs if g>0}&{-g for d,w,vs,gs in F for g in gs if g<0}
  F={o for o in F if set(o[2])<=t and {abs(g) for g in o[3]}<=q};t={a for d,w,vs,gs in F for a in vs};R={r for r in R if set(r)<=t}
  if n==len(F)+len(R):break
 assert [len(F),len(R)]==x['fixed'];missing=sorted(set(ns)-{s[0] for s in F});assert missing==x['missing']
 if missing or not R:upper=-1;req=0
 else:
  pi={int(a):v for a,v in x['pi'].items()};pp={int(a):v for a,v in x['pp'].items()};scale=x['scale'];U={d:max(w*scale+sum(pi[t] for t in vs)+sum(pp[g] if g>0 else -pp[-g] for g in gs) for a,w,vs,gs in F if a==d) for d in ns}
  upper=sum(ns[d]*v for d,v in U.items())-56*min(sum(pi[t] for t in row) for row in R);req=scale*12480
 assert upper==x['upper'] and req==x['required'] and (upper<req)==x['closed'];s={'case':name,'CSP_physical_table_equal':True,'direct_trace_row_table_equal':True,'upper':upper,'required':req,'closed':upper<req};(root/f'verified_{name}.json').write_text(json.dumps(s)+'\n');print(s,flush=True)
