"""Find signed integer certificates for each surviving seventeen- or eighteen-point degree spectrum."""
from pathlib import Path
import json,inspect,sys
import numpy as np
p=Path(__file__).resolve().parent
sys.path.insert(0,str(p.parent/'fourteen'))
import prices
v=int(sys.argv[1]);raw=np.fromfile(p/f'degree19_data{v}.bin',dtype=np.int32)
pad,ns,nr=map(int,raw[:3]);stars=raw[3:3+17*ns].reshape(-1,17).copy();stars[:,0]+=8;rows=raw[3+17*ns:].reshape(-1,13)
if v==17:rows=rows[rows[:,12]<=1]
data=pad,stars,rows
env=dict(prices.__dict__,here=p)
a=inspect.getsource(prices.domain).replace('gd-9','gd-8').replace('gd[s]-9','gd[s]-8').replace('range(9,15)','range(8,16)').replace('D=2*((up-11880)//12)','D=(up-12210)//6;D-=int(D%2==0)').replace('if D<12','if D<1').replace('>=11952','>=12216').replace('r=r[av[R[r]].all(1)]','r=r[av[R[r]].all(1)&(de[r]<=D)]').replace('23760','24420')
b=inspect.getsource(prices.make).replace('np.arange(ns),14','np.arange(ns),15').replace('14*ns','15*ns').replace('s[:,0]-9','s[:,0]-8').replace('np.full(nr,6)','np.full(nr,8)').replace('len(gr),7','len(gr),9')
c=inspect.getsource(prices.separate).replace('range(7)','range(9)').replace(']*7',']*9').replace('11952','12216').replace('zeros(k),72','zeros(k),6').replace('+72*int','+6*int').replace('spectrum_prices','spectrum19_certificates')
exec(a+'\n'+b+'\n'+c,env)
(p/'spectrum19_certificates').mkdir(exist_ok=True);source=[tuple(map(int,l.split()[:8]))for l in (p/f'degree19_spectra{v}.txt').open()]
if len(sys.argv)>2:source=[h for h in source if h[-1]==int(sys.argv[2])]
name=p/f'spectrum19_lp{v}.jsonl'
old={}
if name.is_file():
 for l in name.open():
  h,res=json.loads(l);old[tuple(h)]=res
with name.open('a',1)as out:
 for i,h in enumerate(sorted(source,key=lambda e:(e[-1],e))):
  if h in old:continue
  dom=env['domain'](data,h);res=env['separate'](data,h,dom,v) if dom is not None else 'empty'
  out.write(json.dumps([h,res])+'\n');print(v,i+1,h,res,flush=True)
