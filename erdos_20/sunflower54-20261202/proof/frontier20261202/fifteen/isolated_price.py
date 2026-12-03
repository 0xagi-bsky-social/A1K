"""Check colored common graphs and row charges for isolated degree-fifteen sites."""
from pathlib import Path
import sys,json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
p=Path(__file__).resolve().parent
v,h,low=map(int,sys.argv[1:]);data=[];tags=set()
for l in (p/f'isolated{v}_{h}.txt').open():
 w,d,B,b,*g=map(int,l.split())
 if d<low:continue
 tags.update(g);data.append((w,d,B,b,g))
tags=sorted(tags);index={a:i for i,a in enumerate(tags)};G=len(tags);rows=[];cols=[];vals=[];target=[];groups=[]
# Score w - graph prices - slope*d + q*B + r*(w-B) + t*b
for i,(w,d,B,b,gs) in enumerate(data):
 sign=1 if d==15 else -1
 for g in gs:rows.append(i);cols.append(index[g]);vals.append(sign)
 for j,value in enumerate([d,-B,B-w,-b,int(d==15),int(d!=15)]):
  rows.append(i);cols.append(G+j);vals.append(value)
 target.append(w);groups.append(int(d!=15))
A=coo_matrix((vals,(rows,cols)),shape=(len(data),G+6)).tocsr();W=np.asarray(target,dtype='int64');groups=np.asarray(groups)
expected=np.r_[np.zeros(G),220,-3240*h,3240*h-11880,-3*(220-10*v),h,v-h]
res=linprog(expected,A_ub=-A,b_ub=-W,bounds=[(-1000,1000)]*(G+1)+[(0,100)]*3+[(-10000,10000)]*2,method='highs',options={'threads':1})
assert res.success,res.message
scale=100000;price=np.rint(scale*res.x[:-2]).astype('int64')
remain=scale*W-A[:,:-2]@price;UB=int(np.int64(expected[:-2])@price)+h*int(remain[groups==0].max())+(v-h)*int(remain[groups==1].max())
print('sites',v,'isolated',h,'minimum',low,'signed objective upper',UB/scale,'lower',11952,'eliminated',UB<scale*11952,flush=True)
if UB<scale*11952:(p/f'isolated_proof{v}_{h}_{low}.json').write_text(json.dumps({'scale':scale,'price':price.tolist(),'tags':tags,'upper':UB})+'\n')
