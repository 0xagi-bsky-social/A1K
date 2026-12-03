from pathlib import Path
import subprocess,sys
d=Path(__file__).resolve().parent
with (d/'literal.log').open('w',1) as o:
 for k in range(15,7,-1):
  for v,m in [(18,16),(17,15),(18,15),(17,14),(18,14)]:
   if m<k:continue
   out=d/f'literal_{v}_{m}_{k}.out'
   r=subprocess.run([d/'literal',d.parents[1]/'frontier20261120_push/next/all_links.txt',str(k),str(v),str(m),out],capture_output=True,text=True,check=True)
   print(r.stdout.strip(),file=o,flush=True)
