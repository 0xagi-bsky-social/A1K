"""Check the full Pasch-component port assignments under the nineteen-neighbor bound."""
from pathlib import Path
import sys
p=Path(__file__).resolve().parent
s=(p/'pasch_eight.py').read_text().replace("here.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin'","here/'cells55_m15_d19.bin'").replace('(D.min(1)==8)&((D>=14).sum(1)<=1)','(D.min(1)==8)').replace('pasch_eight_{V}','pasch19_{V}')
exec(compile(s,str(p/'pasch_eight.py'),'exec'),{'__name__':'__main__','__file__':str(p/'pasch_eight.py')})
