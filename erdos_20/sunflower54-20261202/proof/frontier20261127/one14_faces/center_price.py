"""Price all labeled rows of one fixed physical star by agreeing all edge colors at its neighbors."""
import itertools,json,sys,subprocess
from collections import defaultdict
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from price import cases,here,parent

def parse(path,ns):
 with path.open() as f:
  d,i,W,neighbors=map(int,next(f).split());h=[list(map(int,next(f).split())) for _ in range(d)]
  domains=[];members=[]
  for q in range(neighbors):
   first,k,n,*mem=map(int,next(f).split());assert first==q and len(mem)==k;members.append(mem)
   bag=[]
   for _ in range(n):
    w,g,*x=map(int,next(f).split());assert len(x)==3*k
    bag.append((g,w,tuple((j,q,*x[l:l+3]) for j,l in zip(mem,range(0,len(x),3)))))
   domains.append(bag)
  assert not f.read()
 tokens={z for b in domains for g,w,ts in b for z in ts}
 # At q, pair colors are in ascending order of the other two ordinary labels.
 bypoint=defaultdict(set)
 for z in tokens:bypoint[z[:2]].add(z)
 faces=[]
 for j,(mask,rootB) in enumerate(h):
  a,b,c=[q for q in range(neighbors) if mask>>q&1]
  B=defaultdict(list);C=defaultdict(list)
  for z in bypoint[j,b]:B[z[3]].append(z)
  for z in bypoint[j,c]:C[z[3:]].append(z)
  cells=set()
  for x in bypoint[j,a]:
   for y in B[x[3]]:
    for z in C[x[4],y[4]]:
     score=rootB+x[2]+y[2]+z[2]
     if 216<=score<=336 and score%6==0:cells.add((x,y,z))
  faces.append(cells)
 while True:
  supplies={z for b in domains for g,w,ts in b for z in ts}
  newF=[{r for r in cells if all(z in supplies for z in r)} for cells in faces]
  role={z for cells in newF for x in cells for z in x}
  newD=[[p for p in bag if all(z in role for z in p[2])] for bag in domains]
  if (all(len(x)==len(y) for x,y in zip(faces,newF)) and all(len(x)==len(y) for x,y in zip(domains,newD))):break
  faces,domains=newF,newD
 return d,i,W,faces,domains

def check(W,faces,dom,counts,prices,deg,scale):
 if any(not x for x in faces) or any(not b for b in dom):return None
 return (W*scale+sum(v*deg[g] for g,v in enumerate(counts) if v)
  +sum(max(w*scale-deg[g]-sum(prices[z] for z in tags) for g,w,tags in b) for b in dom)
  +sum(max(sum(prices[z] for z in r) for r in f) for f in faces))

def solve(W,faces,dom,counts):
 dims={'donors':sum(map(len,dom)),'faces':sum(map(len,faces))}
 if any(not x for x in faces) or any(not b for b in dom):return dict(dims,empty=True)
 ds=[d for d,c in enumerate(counts) if c];tokens=sorted({z for b in dom for g,w,t in b for z in t})
 idx={z:j for j,z in enumerate(tokens)};N=len(idx);cols={g:N+j for j,g in enumerate(ds)};R=N+len(ds);J=R+len(dom)
 rhs=np.array([0]*N+[counts[g] for g in ds]+[1]*(len(dom)+len(faces)));b=[];ri=[];ci=[];v=[]
 def add(w,tags):
  j=len(b);b.append(w)
  for k,y in tags:ri.append(k);ci.append(j);v.append(y)
 for q,bank in enumerate(dom):
  for g,w,ts in bank:add(-w,[(R+q,1),(cols[g],1)]+[(idx[t],1) for t in ts])
 for j,cells in enumerate(faces):
  for f in sorted(cells):add(0,[(J+j,1)]+[(idx[t],-1) for t in f])
 mat=coo_matrix((v,(ri,ci)),shape=(len(rhs),len(b))).tocsr()
 sol=linprog(b,A_eq=mat,b_eq=rhs,bounds=(0,None),method='highs')
 if sol.success:
  scale=10000;y=[round(-float(k)*scale) for k in sol.eqlin.marginals]
  pr={z:y[k] for z,k in idx.items()};dg={g:y[k] for g,k in cols.items()};upper=check(W,faces,dom,counts,pr,dg,scale)
  return dict(dims,scale=scale,upper=upper,token_prices=[[list(z),w] for z,w in pr.items() if w],degree_prices=dg,open=upper>=11940*scale)
 assert sol.status==2
 # An infeasible local balance system: use a bounded normalized dual separator.
 # For scale zero, a strictly negative upper bound is an exact contradiction.
 B=mat.T.tocsr()
 rr=linprog(rhs,A_ub=-B,b_ub=np.zeros(B.shape[0]),bounds=(-1,1),method='highs')
 assert rr.success and rr.fun<-.00001
 y=[round(float(k)*1000000) for k in rr.x];pr={z:y[k] for z,k in idx.items()};dg={g:y[k] for g,k in cols.items()}
 upper=check(W,faces,dom,counts,pr,dg,0)
 assert upper<0,(rr.fun,upper)
 return dict(dims,scale=0,upper=upper,token_prices=[[list(z),w] for z,w in pr.items() if w],degree_prices=dg,open=False)

def run(cid,center,which):
 n,ns=next((n,g) for i,n,g in cases() if i==cid)
 flags=(parent/'price56_17' if n==17 else here)/'row_flags.txt'
 dest=here/f'anchor{cid}_{center}';dest.mkdir(exist_ok=True)
 inp=dest/'inventory.txt';inp.write_text(' '.join(map(str,ns))+'\n')
 ids=[int(k[1]) for l in flags.open() if (k:=l.split(None,3))[0]==str(center)]
 if not which:which=ids
 for i in which:
  out=dest/f'root{i}.json'
  if out.exists():continue
  ports=dest/f'ports{i}.txt'
  subprocess.run(['/tmp/sun_one14_ports',flags,inp,str(center),str(i),ports],check=True)
  d,idx,W,faces,dom=parse(ports,ns);ct=ns.copy();ct[d]-=1
  z=solve(W,faces,dom,ct);z['root']=[d,idx];z['W']=W
  temp=out.with_suffix('.tmp');temp.write_text(json.dumps(z,separators=(',',':'))+'\n');temp.replace(out)
  print(cid,d,i,z['donors'],z['faces'],z.get('open'),z.get('upper'),z.get('scale'),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),list(map(int,sys.argv[3:])))
