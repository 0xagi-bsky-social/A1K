"""Memory-bounded integer dual pricing with a small working set and a full sparse-column scan."""
from array import array
from pathlib import Path
from collections import Counter
import json,sys,random,struct,subprocess
import numpy as np
from scipy.sparse import csr_matrix
from scipy.optimize import linprog
p=Path(__file__).resolve().parent;dat=p.parents[1]/'frontier20261120_push/next/all_links.txt'
board=int(sys.argv[1]);ns=Counter(map(int,sys.argv[2:]));assert sum(ns.values())==board and sum(d*c for d,c in ns.items())==220
name='_'.join(map(str,[board,*sorted(ns.elements())]));q=p/'grade';q.mkdir(exist_ok=True);bank=q/(name+'.bank');rows=q/(name+'.rows')
if not rows.exists():subprocess.run([sys.executable,p/'grade_rows.py',*sys.argv[1:]],check=True)
if not bank.exists():
 part=q/(name+'.building')
 with (q/(name+'.banklog')).open('w') as out:subprocess.run([p/'grade_links',dat,rows,part,*sys.argv[1:]],stdout=out,check=True)
 part.replace(bank)
block=q/(name+'.bin');vocab=q/(name+'.voc');target=q/(name+'.cut.json')
if not block.exists() or not vocab.exists():subprocess.run([p/'grade_pack',bank,rows,block,vocab],check=True)
N=sum(1 for _ in vocab.open());cols=array('i');vals=array('h');ptr=array('i',[0]);grp=array('b');grade=sorted(ns);W=0;rd=0
caps={9:359,10:442,11:533,12:636,13:741,14:858}
def add(i,v):cols.append(i);vals.append(v)
with block.open('rb') as f:
 while head:=f.read(12):
  d,w,n=struct.unpack('iii',head);a=array('i');a.frombytes(f.read(4*n));grp.append(d)
  for k in a:add(abs(k)-1,1 if k>0 else -1)
  if d:
   add(N+grade.index(d),-1);diff=w-caps[d]
   assert -32768<=diff<=0,(d,diff)
   if diff:add(N+len(grade)+1,diff)
   W+=1
  else:add(N+len(grade),1);rd+=1
  ptr.append(len(cols))
J=N+len(grade)+2;A=csr_matrix((np.frombuffer(vals,dtype=np.int16),np.frombuffer(cols,dtype=np.int32),np.frombuffer(ptr,dtype=np.int32)),shape=(len(grp),J))
qty=np.array([0]*N+[ns[d] for d in grade]+[-55,sum(ns[d]*caps[d] for d in grade)-11952])
gg=np.frombuffer(grp,dtype=np.int8);rng=np.random.default_rng(55);sel=np.zeros(A.shape[0],bool);sel[W:]=True
for d in grade:
 pool=np.flatnonzero(gg==d)
 if not len(pool):
  target.write_text(json.dumps(dict(board=board,ds=sorted(ns.elements()),missing=d))+'\n');print('missing grade',d,flush=True);sys.exit()
 sel[rng.choice(pool,min(60,len(pool)),False)]=True
print('compressed matrix',name,A.shape,A.nnz,'working',sum(sel),flush=True)
for iteration in range(120):
 ix=np.flatnonzero(sel);lp=linprog(qty,A_ub=A[ix].astype(np.float64),b_ub=np.zeros(len(ix)),bounds=[(-1,1)]*(J-1)+[(0,1)],options={'threads':1,'presolve':True})
 assert lp.success;pi=np.rint(1e6*lp.x).astype(np.int64);res=A@pi
 U={d:int(res[gg==d].max()) for d in grade};L=int(res[W:].max());exact=int(qty@pi)+sum(ns[d]*U[d] for d in grade)+55*L
 print(iteration,'active',len(ix),'approx',round(lp.fun,8),'integer',exact,'scale',pi[-1],'range',max(U.values()),L,flush=True)
 if exact<0 or lp.fun>=-1e-8:
  target.write_text(json.dumps({'board':board,'ds':sorted(ns.elements()),'upper':exact,'wscale':int(pi[-1]),'closed':exact<0,'price':[int(x) for x in pi],'star_slack':U,'row_slack':L,'surplus':int(qty[-1])},separators=(',',':'))+'\n');break
 for d in grade:
  ids=np.flatnonzero((gg==d)&(~sel)&(res>0))
  if not len(ids):continue
  m=min(500,len(ids));order=np.argpartition(res[ids],-m)[-m:];sel[ids[order]]=True
else:print('working set exhausted with no strict conclusion',flush=True)
