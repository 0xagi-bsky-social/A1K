"""Replay all grade and root/spectrum coverage joins of the compulsory nineteen-neighborhood proof."""
from pathlib import Path
from collections import Counter
from itertools import combinations_with_replacement
from hashlib import sha256
import json
p=Path(__file__).resolve().parent
openids=(17,20,21,23,24,31,32,33,34,35)
def read(path):return [list(map(int,s.split()))for s in path.open()]
# Enumerate partitions with an independent multiplicity recursion in the reverse grade order.
allh=set()
def descend(d,n,s,c):
 if d==7:
  if n*7==s:allh.add(tuple([n,*c,1]))
  return
 for j in range(n+1):
  remain=s-d*j
  if 7*(n-j)<=remain<=(d-1)*(n-j):descend(d-1,n-j,remain,[j,*c])
descend(15,17,204,[]);assert len(allh)==15596
rows=read(p/'no19_surviving.txt');base={tuple(r[:10])for r in rows};assert len(base)==len(rows)==783 and base<=allh
assert len([h for h in base if not h[0]])==54
terminal=read(p/'no19_hist_terminal.txt');assert [(i,z)for i,z,n in terminal]==[(i,0)for i in openids]
inputs=[p/'no19_spectra',p/'no19_assignment',p/'no19_hist_roots',p/'assignment_bounds.hpp',p/'no19_surviving.txt',p/'no19_hist_terminal.txt',p/'rooted_star_tokens.txt',p/'rooted_row_tokens.txt',p/'token_roots.txt',p/'domain55.txt',p/'seven_all_known.txt',p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin',p.parents[1]/'frontier20261120_push/next/tokens.txt',p.parents[1]/'frontier20261120_push/next/all_links.txt'];tot=0
for i in openids:
 eps={}
 for l in(p/f'seven_tail_{i}.txt').open():
  a,b=l.split('|');h=tuple(map(int,a.split()));m=sum(1<<v for v in map(int,b.split()));assert m.bit_count()==h[0];eps.setdefault(h,set()).add(m)
 entry={h for h in base if h[0]==0 or h in eps};e=read(p/f'no19_profiles_{i}.txt');assert entry==set(map(tuple,e)) and len(e)==len(entry)
 rr=read(p/f'no19_marked_{i}.out');r={tuple(l[:10])for l in rr};assert r<=entry and len(r)==len(rr)
 low={h for h in r if 7*h[0]+8*h[1]+9*h[2]<=55};cells={(t,*h)for h in low for t in (eps[h]if h[0]else {0})}
 planned=read(p/f'no19_tasks_{i}.txt');assert set(map(tuple,planned))==cells and len(planned)==len(cells)
 records=read(p/f'no19_physical_{i}.txt');assert all(row[0]==0 for row in records)and len(records)==len(cells)and {tuple(row[1:])for row in records}==cells
 print(i,'entered',len(e),'marked survivors',len(r),'colored site assignments',len(records),'unexcluded',0);tot+=len(records)
 inputs.extend(p/n for n in (f'no19_profiles_{i}.txt',f'no19_marked_{i}.out',f'seven_tail_{i}.txt',f'no19_tasks_{i}.txt',f'no19_physical_{i}.txt'))
assert set(range(37))-set(openids)<=set(json.loads((p/'order55_inventory.json').read_text())['covered_roots'])
print('verified 37 roots; independent population inventory',len(allh),'initial survivors',len(base),'exact marked terminal rows',tot,'unexcluded',0)
(p/'no19_receipt.json').write_text(json.dumps({str(f):sha256(f.read_bytes()).hexdigest() for f in inputs},indent=2)+'\n')
