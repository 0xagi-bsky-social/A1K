from pathlib import Path
import subprocess,sys
d=Path(__file__).resolve().parent
for v in (17,18):
 subprocess.run(['g++','-O3','-std=c++20','-march=native','-DFAST_TAIL_COUNTS','-DDYNAMIC_TAIL',f'-DBOARD={v}','-I'+str(d.parents[1]/'frontier20261120_push/next'),d/'exact.cpp','-o',d/f'exact{v}'],check=True)
for k in map(int,sys.argv[1:]):
 for v,m in [(18,16),(17,15),(18,15),(17,14),(18,14)]:
  orig=d/f'literal_{v}_{m}_{k}.out'
  if not orig.exists() or k>m:continue
  data=[l.split() for l in orig.read_text().splitlines()]
  ids={int(l[0]) for l in data if l[1]=='retained'};out=d/f'exact_{v}_{m}_{k}.out'
  done={int(l.split()[0]) for l in out.read_text().splitlines() if l.split()[1]=='0'} if out.exists() else set()
  todo=d/f'todo_{v}_{m}_{k}.txt';todo.write_text(''.join(f'{i}\n' for i in sorted(ids-done)))
  subprocess.run([d/f'exact{v}',d.parents[1]/'frontier20261120_push/next/all_links.txt',todo,str(k),str(m),out],check=True)
  assert len(out.read_text().splitlines())==len(ids)
  print('done',v,m,k,len(ids),flush=True)
