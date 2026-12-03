"""Match both oriented row occurrences at every site in the two Pasch components."""
from itertools import combinations,permutations,product
from collections import defaultdict
from pathlib import Path
import json
p=Path(__file__).resolve().parent;pair=set();flags=p.parent/'one14_faces/row_flags.txt'
for l in flags.open():
 if l.split(' ',1)[0] not in ('13','14'):continue
 d,j,w,n,*tabs=map(int,l.split());E=tabs[::20];U=[sum(not(x&y) for x in E) for y in E]
 for b in range(n):
  bit=1<<b;two=[i for i,e in enumerate(E) if bit&e]
  if len(two)!=2 or E[two[0]]&E[two[1]]!=bit:continue
  sets=[]
  for i in two:
   e=E[i];a=e^bit
   if any(z!=e and z&a==a for z in E):break
   B=tabs[20*i+1];perm=list(permutations([v for v in range(n) if e>>v&1]));opts=[]
   for k,(x,y,z) in enumerate(perm):
    if x==b:opts.append((tuple(tabs[20*i+2+3*k:20*i+5+3*k]),B,U[i]))
   sets.append(opts)
  if len(sets)!=2:continue
  for q,z in product(*sets):
   pair.add((d,q,z));pair.add((d,z,q))
marks=json.loads((p/'eight_small_marks_4.json').read_text());graphs=json.loads((p/'eight_graph_rows.json').read_text())
allout=[]
for mark,data in zip(marks,graphs):
 if not data['candidate']:continue
 E=mark['edges'];H=set(mark['high']);pt={s:[i for i,e in enumerate(E) if e>>s&1] for s in range(mark['use'])}
 assert all(len(v)==2 for v in pt.values());links=[None]*len(E)
 for i,(e,rows) in enumerate(zip(E,data['rows'])):
  coords=[v for v in range(mark['use']) if e>>v&1];out=[]
  for ab,ac,bc,*rest in rows:
   # The marked root-p edge in this example is a two-edge matching, whose graph color is recovered below.
   out.append(((ab,ac,rest[0],rest[3]),(ab,bc,rest[1],rest[4]),(ac,bc,rest[2],rest[5])))
  links[i]=(coords,out)
 # Obtain the graph ID measured from the root-p end to each site directly from its raw link flags.
 raw=next(l for l in flags.open() if l.startswith('8 '+str(mark['root'])+' '));z=list(map(int,raw.split()))[4:];root=[z[k+2:k+5] for k in range(0,len(z),20)]
 hist=[];pieces=[];remaining=set(range(8))
 while remaining:
  comp={min(remaining)}
  while True:
   new=comp|{i for s,ids in pt.items() if set(ids)&comp for i in ids}
   if new==comp:break
   comp=new
  remaining-=comp;order=sorted(comp);assert len(order)==4
  sols=[]
  for chosen in product(*(range(len(links[i][1])) for i in order)):
   tokens=defaultdict(list)
   for i,k in zip(order,chosen):
    vs,opts=links[i]
    for v,rg,(b,c,w,u) in zip(vs,root[i],opts[k]):tokens[v].append(((rg,b,c),w,u))
   if all((14 if v in H else 13,*q) in pair for v,q in tokens.items()):sols.append(chosen)
  hist.append(len(sols));pieces.append(sols)
 allout.append({'root':mark['root'],'mark':sorted(H),'counts':hist,'choices':pieces})
 print(mark['root'],sorted(H),hist,flush=True)
(p/'eight_double.json').write_text(json.dumps(allout,separators=(',',':'))+'\n')
