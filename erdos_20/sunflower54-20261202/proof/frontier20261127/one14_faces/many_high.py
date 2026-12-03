"""Project all small-site rows in an 18-site maximum-fourteen family using the two disjoint small degrees."""
from collections import Counter
from itertools import combinations_with_replacement
from pathlib import Path
import sys,subprocess,json,hashlib
from array import array
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
p=Path(__file__).resolve().parent
out=p/'many_high';out.mkdir(exist_ok=True);data=p.parents[1]/'frontier20261120_push/next/all_links.txt'
caps={8:288,9:359,10:442,11:533,12:636,13:741,14:858}
def inventories(h):
 return [t for t in combinations_with_replacement(range(8,14),18-h) if sum(t)==224-14*h and sum(caps[d] for d in t)+caps[14]*h>=12480]
def run(h,j,ds):
 ns=Counter(ds+(14,)*h);keys=sorted(ns);k=ns[8]+ns[9];slack=sum(m*caps[d] for d,m in ns.items())-12480
 name=f'{h}_{j}';dest=out/f'price_{name}.json'
 if dest.exists():return
 # Nearby budgets share a physical bank. The exact slack is imposed before combining stars.
 gap=(slack+7)//8*8;bank=out/f'physical_{h}_{k}_{gap}.txt'
 if not bank.exists():subprocess.run(['/tmp/sf_nov27_many_high_graph',data,bank,str(h),str(k),str(gap),'1'],check=True,stdout=subprocess.DEVNULL)
 F=[(d,w,tuple(v[:d]),tuple(v[d:])) for d,w,*v in (map(int,l.split()) for l in bank.open()) if d in ns and caps[d]-w<=slack]
 # There is no physical type with an omitted small neighbor in an ordinary star when all labels are used.
 alltags=sorted({t for d,w,v,g in F for t in v});tagfile=out/f'tags_{name}.txt';tagfile.write_text('0 0 '+' '.join(map(str,alltags))+'\n')
 rfile=out/f'rows_{name}.txt';subprocess.run(['/tmp/sf_nov27_many_high_opposite',tagfile,rfile,*map(str,ds+(14,)*h)],check=True)
 R={tuple(map(int,l.split())) for l in rfile.open()};orig=[len(F),len(R)]
 while True:
  rt={v for r in R for v in r};Gs={g for d,w,t,gs in F if d<=9 for g in gs}&{g for d,w,t,gs in F if d>9 for g in gs}
  Fs=[s for s in F if set(s[3])<=Gs and set(s[2])<=rt];ft={v for d,w,t,gs in Fs for v in t};Rs={r for r in R if set(r)<=ft};done=len(Fs)==len(F) and len(Rs)==len(R);F,R=Fs,Rs
  if done:break
 missing=sorted(set(keys)-{s[0] for s in F});scale=0;upper=-1
 doc={'h':h,'j':j,'ds':ds,'k':k,'slack':slack,'bank':bank.name,'raw':orig,'fixed':[len(F),len(R)],'missing':missing}
 if not missing and R:
  tk={t:i+len(keys) for i,t in enumerate(sorted({v for r in R for v in r}))};start=len(tk)+len(keys);gg={v:start+i for i,v in enumerate(sorted(Gs))};J=start+len(gg)
  rr=array('i');cc=array('i');vv=array('i');W=[]
  def add(w,items):
   j=len(W);W.append(w)
   for r,v in items:rr.append(r);cc.append(j);vv.append(v)
  for d,w,t,gs in F:add(w,[(keys.index(d),1),*[(tk[a],v) for a,v in Counter(t).items()],*[(gg[g],(1 if d<=9 else -1)*v) for g,v in Counter(gs).items()]])
  for r in R:add(0,[(J,1),*[(tk[v],-a) for v,a in Counter(r).items()]])
  A=coo_matrix((np.asarray(vv),(np.asarray(rr),np.asarray(cc))),shape=(J+1,len(W))).tocsr();rhs=np.array([ns[d] for d in keys]+[0]*(J-len(keys))+[56])
  sol=linprog(-np.array(W),A_eq=A,b_eq=rhs,bounds=(0,None),method='highs',options={'threads':1})
  if sol.success:scale=100000;y=sol.eqlin.marginals
  else:
   assert sol.status==2;sol=linprog(-rhs,A_ub=A.T,b_ub=np.zeros(len(W)),bounds=(-1,1),method='highs',options={'threads':1});assert sol.success and sol.fun<0;scale=0;y=sol.x
  pi={t:round(y[i]*(scale or 1000000)) for t,i in tk.items()};pp={t:round(y[i]*(scale or 1000000)) for t,i in gg.items()}
  mx={d:max(scale*w+sum(pi[t] for t in v)+(1 if d<=9 else -1)*sum(pp[g] for g in q) for a,w,v,q in F if a==d) for d in ns};lo=min(sum(pi[t] for t in r) for r in R);upper=sum(m*mx[d] for d,m in ns.items())-56*lo
  doc.update({'pi':pi,'pp':pp,'U':mx,'lo':lo})
 doc.update({'scale':scale,'upper':upper,'required':12480*scale,'closed':upper<12480*scale});dest.write_text(json.dumps(doc,separators=(',',':'))+'\n');print(name,'slack',slack,doc['fixed'],upper,12480*scale,doc['closed'],flush=True)
if __name__=='__main__':
 for a in sys.argv[1:]:
  h=int(a.split(':')[0]);ds=inventories(h);ids=range(len(ds)) if ':' not in a else [int(a.split(':')[1])];items=sorted([(j,ds[j]) for j in ids],key=lambda z:sum(caps[d] for d in z[1]))
  for j,z in items:run(h,j,z)
