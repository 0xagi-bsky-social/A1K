"""Price the number of disconnected common links at each of the four corners of a member."""
from pathlib import Path
import numpy as np,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
name=p/'refined_degree19_data17.bin'
if not name.is_file():
 with (p/'refined17.bin').open('rb')as f:
  pad,ns,nr=np.fromfile(f,dtype=np.int32,count=3);stars=np.fromfile(f,dtype=np.int32,count=ns*17);rows=np.fromfile(f,dtype=np.uint64,count=nr);assert not f.read()
 table=np.zeros((nr,13),dtype=np.int32)
 for j in (4,3,2,1):table[:,j]=(rows&8191).astype(np.int32);rows>>=13
 table[:,0]=rows;grades=np.array([int(l.split()[0])for l in (q/'tokens.txt').open()]);g=grades[table[:,1:5]//4]
 for d in range(8,16):table[:,5+d-8]=(g==d).sum(1)
 with name.open('wb')as f:
  np.array([pad,ns,nr],dtype=np.int32).tofile(f);stars.tofile(f);table.tofile(f)
s=(p/'spectrum19_prices.py').read_text().replace('degree19_data{v}.bin','refined_degree19_data{v}.bin').replace('spectrum19_certificates','refined17_certificates').replace('spectrum19_lp','refined17_lp')
s=s.replace("exec(a+'\\n'+b+'\\n'+c,env)","a=a.replace('if D<1','if D<3').replace('>=12216','>=12228')\nc=c.replace('12216','12228').replace('zeros(k),6','zeros(k),18').replace('+6*int','+18*int')\nexec(a+'\\n'+b+'\\n'+c,env)")
if len(sys.argv)>3:
 s=s.replace('name=p/f\'refined17_lp{v}.jsonl\'','source=sorted(source,key=lambda h:(sum(n!=0 for n in h),h))[:int(sys.argv[3])]\nname=p/f\'refined17_lp{v}.jsonl\'')
exec(compile(s,str(p/'refined17_prices.py'),'exec'),{'__file__':str(p/'refined17_prices.py'),'__name__':'__main__'})
