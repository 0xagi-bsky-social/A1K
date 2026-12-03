"""Integer trace certificates for concrete pairs of complete stars."""
from hub15 import *
from functools import lru_cache
@lru_cache(maxsize=6)
def terminal_model(c,g,banned,avoid):return model(c,18,g,banned,empty_points=avoid)
def price(c,j,h,g,K,v,banned,stored=None):
 f,tr,cs,cap=terminal_model(c,g,frozenset(banned),(1<<h) if c==29 else 0)
 cs=list(cs);cap=list(cap);ct=list(v)
 for q in g:ct[view(c,K,q)]-=1
 for i,nt in enumerate(ct):
  assert nt>=0
  ix=[a for a,t in enumerate(tr) if view(c,K,t)==i]
  for a in ix:cap[a]=min(cap[a],nt)
  cs.append((tuple((a,1) for a in ix),nt));cs.append((tuple((a,-1) for a in ix),-nt))
 u,cer,point=opt(tr,cs,cap,stored);return len(f)+u,cer
def run_term(c,check):
 ft=HERE/f'hub15-terminal-{c}.json';old=json.loads(ft.read_text()) if check else []
 K,vs,_,_=hub_domain(c)
 caplog=json.loads((HERE/f'global15-{c}-18.json').read_text());ban=set()
 for (orb,x),(y,u,unused) in zip(orbit_trace(c,18),caplog['tests']):
  assert x==y
  if u<57:ban.update(orb)
 blocks=json.loads((HERE/f'hub15-attached-{c}.json').read_text());leave=json.loads((HERE/f'hub15-exterior-{c}.json').read_text())
 assert len(blocks)==len(leave);ledger=[];openct=0
 for (j,h,attached),(jj,js) in zip(blocks,leave):
  assert j==jj
  for i in js:
   val,p=price(c,j,h,tuple(attached[i]),K,vs[j],ban,old[len(ledger)][3] if check else None)
   row=[j,i,val,p];openct+=val>=57
   if check:assert row==old[len(ledger)]
   ledger.append(row)
  print('hub residual',c,j,len(js),'still open',openct,flush=True)
 if not check:ft.write_text(json.dumps(ledger,separators=(',',':'))+'\n')
 print('HUB TERMINAL',c,len(ledger),'not excluded',openct,flush=True)
if __name__=='__main__':
 for c in map(int,sys.argv[2:]):run_term(c,sys.argv[1]=='check')
