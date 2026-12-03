"""Recheck the degree-eight catalogue while tightening the currently proved bound on peak codegrees."""
from pathlib import Path
import sys,subprocess
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
cap=int(sys.argv[1]);v=int(sys.argv[2]);assert cap in (0,1,2)
raw=p/f'cells15_peakcap{cap}.bin'
if not raw.exists():
 src=p/'cells15_peakcap3.bin';from itertools import combinations
 keys=[([i for i in range(16)if i>>a&1],[i for i in range(16)if i>>b&1],[i for i in range(16)if i>>a&1 and i>>b&1])for a,b in combinations(range(4),2)]
 data=src.read_bytes();dst=bytearray()
 for off in range(0,len(data),16):
  c=data[off:off+16]
  if any(sum(c[t]for t in g)>cap and sum(c[t]for t in u)==15 and sum(c[t]for t in w)==15 for u,w,g in keys):continue
  dst.extend(c)
 raw.write_bytes(dst)
source=p/f'ordered8_{v}.txt' if cap==2 else p/f'tight8_{v}_{cap+1}.txt';out=p/f'tight8_{v}_{cap}.txt'
subprocess.run([p/'ordered_eight',str(v),'0',q/'tokens.txt',q/'all_links.txt',raw,source,out],check=True)
