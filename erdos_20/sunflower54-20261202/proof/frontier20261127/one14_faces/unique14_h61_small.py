"""Reapply the strengthened high mark on the smaller bank surviving two earlier independent prices."""
from unique14_h61 import src,here,load,row_allowed
base=here/'low_boundary/i51_544_67dcaf190079/boundary'
rows={tuple(map(int,l.split())) for l in (base/'rows.txt').open()}
a='  ds=[attrs[t][0]';assert src.count(a)==1
source=src.replace(a,'  if row not in rows:return None\n'+a).replace("here/'high_h61'","here/'high_h61_small'")
scope={'row_allowed':row_allowed,'rows':rows};exec(source,scope)
if __name__=='__main__':scope['solve'](51,544,base/'bank.txt',load())
