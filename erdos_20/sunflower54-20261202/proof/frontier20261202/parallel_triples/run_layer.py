from pathlib import Path
import subprocess,sys
d=Path(__file__).resolve().parent
for k in map(int,sys.argv[1:]):
 for v,m in ((17,14),(18,14),(17,15),(18,15),(18,16)):
  orig=d/f'literal_{v}_{m}_{k}.out'
  if k>m:continue
  lines=orig.read_text().splitlines()
  ids={int(q[0]) for l in lines if (q:=l.split())[1]=='retained'}
  output=d/f'layer_{v}_{m}_{k}.out'
  seen={int(l.split()[0]) for l in output.read_text().splitlines() if l.split()[1]=='0'} if output.exists() else set()
  todo=d/f'layer_todo_{v}_{m}_{k}.txt';todo.write_text(''.join(f'{i}\n' for i in sorted(ids-seen)))
  subprocess.run([d/f'layer{v}',d.parents[1]/'frontier20261120_push/next/all_links.txt',todo,str(k),str(m),output],check=True)
  checks=[tuple(map(int,l.split())) for l in output.read_text().splitlines()]
  assert {e[0] for e in checks}==ids and all(e[1]==0 for e in checks)
  print('k',k,'board',v,'degree',m,'selections',len(ids),'nodes',sum(e[2] for e in checks),flush=True)
