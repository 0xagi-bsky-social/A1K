"""Reconcile physical roots, retained-partner labels, final counters and journal counters without rerunning a search."""
from pathlib import Path
from functools import cache
import collections,re,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
allk=[tuple(map(int,l.split()[1:]))for l in (q/'all_links.txt').open()if l.startswith('15 ')]
templates=[tuple(map(int,l.split()[1:]))for l in (q/'pairwide_links.txt').open()]
roots=[k for k in templates if len(k)==15]
assert len(roots)==67 and all(tuple(sorted(k))==tuple(sorted(t))for k,t in zip(roots,allk))
@cache
def graph(k,y):
 es=[r^(1<<y)for r in k if r>>y&1];parts=[]
 while es:
  comp=es.pop();count=1
  while True:
   live=[r for r in es if r&comp]
   if not live:break
   for r in live:comp|=r;es.remove(r);count+=1
  parts.append((comp.bit_count(),count))
 return tuple(sorted(parts))
def check_roles(i):
 f=p/f'marked_domains17_{i}.txt';lines=f.read_text().splitlines();assert lines[-1]in(f'complete {i}',f'excluded {i}')
 if lines[-1]==f'excluded {i}':assert len(lines)==1;return 0
 seen=set()
 for l in lines[:-1]:
  a,j,u=map(int,l.split());assert (a,j,u)not in seen;seen.add((a,j,u))
  assert 12<=len(templates[j])<=14 and graph(roots[i],a)==graph(templates[j],u) and graph(roots[i],a)
 return len(seen)
rx=re.compile(r'result 55 15 (\d+) -1 threshold (\d+) alignments (\d+) pruned (\d+) leaves (\d+) colored (\d+) open (\d+) peak pool (\d+)')
covered={};types=collections.Counter();tot=collections.Counter()
for pat,kind in [('55_17_*_*.out','prior full'),('no_pair_17_*_*.out','isolated full'),('fast17_*_*.out','propagated full')]:
 for f in sorted(p.glob(pat)):
  data=f.read_text().splitlines()
  if not data or not (m:=rx.fullmatch(data[-1])):continue
  i,threshold,*counts=map(int,m.groups());assert 0<=i<67
  if counts[4]:print('open',i,counts[4],f.name);continue
  seg=f.with_suffix('.segments')
  if seg.is_file():
   lines=seg.read_text().splitlines();assert lines[0].endswith(f' 55 15 {i} -1')
   partitions={};check=[0]*6
   for l in lines[1:]:
    a,j,*n=map(int,l.split());assert (a,j)not in partitions and len(n)==6;partitions[a,j]=n
    for k in range(5):check[k]+=n[k]
    check[5]=max(check[5],n[5])
   assert check==counts,(f,check,counts)
  if kind=='propagated full':check_roles(i)
  if i not in covered:
   covered[i]=f.name;types[kind]+=1
   for k,x in zip(('alignments','pruned','leaves','colored','open'),counts):tot[k]+=x
remain=sorted(set(range(67))-covered.keys())
print('roots',len(covered),'of',67,'by evidence',dict(types),'remaining',remain)
print('owned totals',dict(tot))
if len(sys.argv)>1 and sys.argv[1]=='complete':assert not remain
