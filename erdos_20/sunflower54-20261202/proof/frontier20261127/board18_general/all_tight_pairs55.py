from pathlib import Path
import ast,sys
import numpy as np
p=Path(__file__).resolve().parent;q=p.parent/'support26'
code=ast.parse((q/'corner_support.py').read_text())
code.body=[node for node in code.body if not(isinstance(node,ast.ImportFrom) and node.module.startswith('scipy'))]
ns={'__file__':str(q/'corner_support.py'),'__name__':'corners'}
exec(compile(code,str(q/'corner_support.py'),'exec'),ns)
_,rows=ns['build'](55,15,5,0,18,55,True)
T=ns['T'];d=ns['d'];score=ns['score'];single=ns['singleton']
g=56-score[rows].sum(1)//6
u=np.sort(single[rows],axis=1);keep=(d[rows].min(1)>=7)&((g==20)|(2*g+u[:,1:].sum(1)<=59))
keep=(g==20)|(2*g+u[:,1:].sum(1)<=59)
rows=rows[keep];nine=rows[(d[rows]==9).sum(1)>=2]
scoremin=np.partition(d[rows],1,axis=1)[:,:2].sum(axis=1)
sel=rows[scoremin==18];np.savetxt(p/'all_tight_pairs55.txt',np.column_stack((sel,np.zeros(len(sel),dtype=int))),fmt='%i')
print('whole family upper15, support18, rows attaining degree sum18',len(sel))
