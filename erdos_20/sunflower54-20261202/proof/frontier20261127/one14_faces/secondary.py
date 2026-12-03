"""Price all incidences of a second, forced-nonadjacent low site at once."""
import json,subprocess,sys,os
from collections import Counter
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from price import here,parent,cases,engine
from cut_price import setup
from with_exterior import prune

def data(path,secondary,attrs):
 with path.open() as f:
  d,i,W,n=map(int,next(f).split());h=[tuple(map(int,next(f).split())) for j in range(d)];banks=[]
  for q in range(n):
   _,k,size,*ids=map(int,next(f).split());bag=[]
   for _ in range(size):
    w,g,*t=map(int,next(f).split());ts=tuple((j,q,*t[a:a+3]) for j,a in zip(ids,range(0,3*k,3)))
    z=t[3*k:];shapes=z[1:1+z[0]];ex=tuple(z[1+z[0]:])
    assert (len(shapes),len(ex))==(n-1,secondary) if g==secondary else len(shapes)==1
    assert all(attrs[z][0]==g for z in ex)
    signed=tuple((s, -m if g==secondary else m) for s,m in Counter(shapes).items())
    bag.append((g,w,ts,ex,signed))
   banks.append(bag)
 return d,i,W,h,banks

def solve(W,D,F,E,ns,sec):
 info={'ports':sum(map(len,D)),'named_faces':sum(map(len,F)),'second_faces':len(E)}
 if not all(D) or not all(F) or not E:return dict(info,empty=True)
 tokens=sorted({t for b in D for g,w,ts,ex,sh in b for t in ts}|{t for f in F for r in f for t in r});L={z:i for i,z in enumerate(tokens)}
 full=sorted({t for e in E for t in e}|{t for b in D for g,w,ts,ex,sh in b for t in ex});X={t:len(L)+j for j,t in enumerate(full)}
 shapes=sorted({s for b in D for g,w,ts,ex,sh in b for s,c in sh});S={s:len(L)+len(X)+i for i,s in enumerate(shapes)}
 gs=[d for d,n in enumerate(ns) if n];DGR={g:len(L)+len(X)+len(S)+i for i,g in enumerate(gs)};P=len(L)+len(X)+len(S)+len(gs)
 H=P+len(D);J=H+len(F);rhs=[0]*(len(L)+len(X)+len(S))+[ns[g] for g in gs]+[1]*(len(D)+len(F))+[sec]
 obj=[];ri=[];ci=[];v=[]
 def col(c,entries):
  j=len(obj);obj.append(-c)
  for i,a in entries:ri.append(i);ci.append(j);v.append(a)
 for i,b in enumerate(D):
  for g,w,ts,e,sh in b:
   col(w,[(P+i,1),(DGR[g],1),*[(L[z],1) for z in ts],*[(X[z],a) for z,a in Counter(e).items()],*[(S[s],a) for s,a in sh]])
 for j,f in enumerate(F):
  for row in f:col(0,[(H+j,1),*[(L[z],-1) for z in row]])
 for e in E:col(0,[(J,1),*[(X[z],-a) for z,a in Counter(e).items()]])
 M=coo_matrix((v,(ri,ci)),shape=(len(rhs),len(obj))).tocsr()
 print('model',M.shape,M.nnz,flush=True)
 res=linprog(obj,A_eq=M,b_eq=rhs,bounds=(0,None),method=os.getenv('SUNFLOWER_SECONDARY_SOLVER','highs'))
 if res.success:
  scale=100000;y=[round(-float(a)*scale) for a in res.eqlin.marginals]
 else:
  assert res.status==2,res.message
  phase=linprog(rhs,A_ub=-M.T,b_ub=np.zeros(M.shape[1]),bounds=(-1,1),method=os.getenv('SUNFLOWER_SECONDARY_SOLVER','highs'));assert phase.success and phase.fun<-.0000001
  scale=0;y=[round(float(a)*1000000) for a in phase.x]
 p={t:y[j] for t,j in L.items()};x={t:y[j] for t,j in X.items()};s={t:y[j] for t,j in S.items()};dg={g:y[j] for g,j in DGR.items()}
 upper=scale*W+sum(ns[g]*z for g,z in dg.items())
 upper+=sum(max(w*scale-dg[g]-sum(p[z] for z in ts)-sum(x[z] for z in e)-sum(s[t]*v for t,v in sh) for g,w,ts,e,sh in b) for b in D)
 upper+=sum(max(sum(p[z] for z in row) for row in f) for f in F)
 upper+=sec*max(sum(x[z] for z in e) for e in E)
 return dict(info,scale=scale,upper=upper,open=upper>=scale*11940,token_prices=[[t,w] for t,w in p.items() if w],secondary_prices=x,shape_prices=s,degree_prices=dg)

def main(cid,d,sec,ids):
 n,ns=next((n,g) for i,n,g in cases() if i==cid);assert ns[d]==ns[sec]==1 and d!=sec and (6*d-3)+(6*sec-3)+72+69<216
 cat=engine(n);raw,attrs=cat['parse']();dest=here/f'secondary{cid}_{d}_{sec}';dest.mkdir(exist_ok=True);inv=dest/'inventory.txt';inv.write_text(' '.join(map(str,ns))+'\n')
 ext=set();base=setup(raw,attrs,ns,None)[-1];facefile=dest/'lowfaces.txt'
 if not facefile.exists():
  import tempfile
  with tempfile.TemporaryFile('w+t') as allfaces:
   subprocess.run(['/tmp/sun56_17_opposite_rows_n27'],input=base,stdout=allfaces,text=True,check=True);allfaces.seek(0)
   for l in allfaces:
    z=tuple(map(int,l.split()));deg=[attrs[t][0] for t in z]
    if sec in deg and d not in deg:ext.add(z)
  f=facefile.with_suffix('.tmp');f.write_text(''.join(' '.join(map(str,row))+'\n' for row in sorted(ext)));f.replace(facefile)
 else:ext={tuple(map(int,l.split())) for l in facefile.read_text().splitlines()}
 other=ns.copy();other[d]-=1
 for i in ids:
  limit=os.getenv('SUNFLOWER_PRIOR_PRUNE')=='1'
  c=dest/(f'limited{i}.json' if limit else f'root{i}.json')
  if c.exists():continue
  f=dest/f'port{i}.txt'
  if not f.exists():
   temp=f.with_suffix('.tmp');subprocess.run(['/tmp/sun_one14_secondary',here/'row_flags.txt',inv,str(d),str(i),temp,str(sec)],check=True);temp.replace(f)
  _,_,W,h,banks=data(f,sec,attrs)
  if limit:
   from prior_limit import cuts
   donor_ok,face_ok=cuts(cid,d,i,ns)
   banks=[[obj for obj in b if donor_ok(q,obj)] for q,b in enumerate(banks)]
  weak=[[(g,w,ts,ex) for g,w,ts,ex,sh in b] for b in banks]
  F,domain,E=prune(h,weak,ext)
  if limit:F=[{r for r in f if face_ok(j,r)} for j,f in enumerate(F)]
  allowed=[set(b) for b in domain];banks=[[z for z in bag if z[:4] in allowed[q]] for q,bag in enumerate(banks)]
  z=solve(W,banks,F,E,other,sec);z.update(case=cid,root=[d,i],secondary=sec)
  c.write_text(json.dumps(z,separators=(',',':'))+'\n');print(cid,d,i,sec,z.get('open'),z.get('upper'),z.get('scale'),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:4]),list(map(int,sys.argv[4:])))
