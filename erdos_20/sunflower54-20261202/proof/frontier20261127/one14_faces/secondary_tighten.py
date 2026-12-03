"""Apply an exact whole two-low-star dual to restrict a possible actual second star."""
import json,sys,os
from pathlib import Path
from secondary import data,solve
from prior_limit import cuts
from with_exterior import prune
from price import here,engine,cases

def setup(cid,i):
 n,ns=next((n,g) for j,n,g in cases() if j==cid);d=5;sec=7 if cid==113 else 6;other=ns.copy();other[d]-=1
 H=here/f'secondary{cid}_{d}_{sec}';cert=json.loads((H/f'limited{i}.json').read_text())
 attrs=engine(n)['parse']()[1];d,_,W,h,banks=data(H/f'port{i}.txt',sec,attrs);don_gate,face_gate=cuts(cid,d,i,ns)
 banks=[[z for z in b if don_gate(q,z)] for q,b in enumerate(banks)]
 E={tuple(map(int,l.split())) for l in (H/'lowfaces.txt').read_text().splitlines()}
 weak=[[(g,w,ts,ex) for g,w,ts,ex,sh in b] for b in banks];F,weak,E=prune(h,weak,E);F=[{r for r in f if face_gate(j,r)} for j,f in enumerate(F)]
 sets=[set(b) for b in weak];banks=[[z for z in b if z[:4] in sets[q]] for q,b in enumerate(banks)]
 s=cert['scale'];t={tuple(k):v for k,v in cert['token_prices']};x={int(k):v for k,v in cert['secondary_prices'].items()};g={int(k):v for k,v in cert['degree_prices'].items()};shape={int(k):v for k,v in cert['shape_prices'].items()}
 def price(z):
  deg,w,ts,ex,sh=z
  return s*w-g[deg]-sum(t.get(u,0) for u in ts)-sum(x[u] for u in ex)-sum(shape[u]*v for u,v in sh)
 def mark(r):return sum(t.get(u,0) for u in r)
 def ext(r):return sum(x[u] for u in r)
 M=[max(map(price,b)) for b in banks];R=[max(map(mark,f)) for f in F];T=max(map(ext,E));total=s*W+sum(other[k]*v for k,v in g.items())+sum(M)+sum(R)+sec*T
 floor=int(os.getenv('SUNFLOWER_GLOBAL_FLOOR','11940'));assert floor in (11940,11952)
 assert total==cert['upper'] and s>0 and total>=floor*s;gap=total-floor*s
 banks=[[z for z in b if M[q]-price(z)<=gap] for q,b in enumerate(banks)]
 F=[{r for r in f if R[j]-mark(r)<=gap} for j,f in enumerate(F)]
 E={r for r in E if T-ext(r)<=gap}
 unused=next(q for q in range(n-1) if not any((mask>>q)&1 for mask,B in h))
 # The secondary point cannot occur in any root row. Every unused position is equivalent.
 banks=[[z for z in bank if (z[0]==sec)==(q==unused)] for q,bank in enumerate(banks)]
 return sec,h,W,other,H,banks,F,E,unused

def main(cid,root_i):
 sec,h,W,ns,H,D,F,E,u=setup(cid,root_i);print('tight',cid,root_i,'q options',len(D[u]),'all donors',list(map(len,D)),'root rows',list(map(len,F)),'secondary rows',len(E),flush=True)
 floor=int(os.getenv('SUNFLOWER_GLOBAL_FLOOR','11940'));dest=H/f'pinned{root_i}_f{floor}';dest.mkdir(exist_ok=True)
 for j,fix in enumerate(D[u]):
  path=dest/f'star{j}.json'
  if path.exists():continue
  B=[b if t!=u else [fix] for t,b in enumerate(D)]
  ext=[(g,w,ts,ex) for g,w,ts,ex,sh in [fix]][0][3]
  E1={r for r in E if set(ext)&set(r)}
  result=solve(W,B,F,E1,ns,sec);result.update(case=cid,root=[5,root_i],second_option=j,secondary=sec,floor=floor)
  if 'upper' in result:result['open']=result['upper']>=floor*result['scale']
  path.write_text(json.dumps(result,separators=(',',':'))+'\n')
  print(cid,root_i,j,result.get('open'),result.get('upper'),result.get('scale'),flush=True)
if __name__=='__main__':
 for i in map(int,sys.argv[2:]):main(int(sys.argv[1]),i)
