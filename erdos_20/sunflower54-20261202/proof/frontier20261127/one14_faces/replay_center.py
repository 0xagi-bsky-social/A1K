"""Integer replay using a separate opposite-corner row enumeration."""
from pathlib import Path
from collections import defaultdict
from itertools import product
import json,sys
from price import here,cases

def replay(ports,certificate,ns,strict=True,floor=11940):
 all_lines=iter(ports.read_text().splitlines());d,i,W,n=map(int,next(all_lines).split())
 h=[tuple(map(int,next(all_lines).split())) for j in range(d)]
 donors=[]
 for q in range(n):
  p,k,a,*marks=map(int,next(all_lines).split())
  assert p==q and k==len(marks)
  group=[]
  for j in range(a):
   w,g,*v=map(int,next(all_lines).split())
   key=tuple((z,q,v[3*t],v[3*t+1],v[3*t+2]) for t,z in enumerate(marks))
   assert ns[g]>(g==d)
   group.append((g,w,key))
  donors.append(group)
 assert not list(all_lines)
 # Enumerate by the colors common to the first and the opposite edge.
 available=defaultdict(set)
 for group in donors:
  for g,w,rows in group:
   for row in rows:available[row[:2]].add(row)
 faces=[]
 for j,(mask,score) in enumerate(h):
  x,y,z=[b for b in range(n) if mask&(1<<b)];left=defaultdict(list)
  for r in available[j,x]:left[r[3],r[4]].append(r)
  row=set()
  for s in available[j,y]:
   for t in available[j,z]:
    if s[4]!=t[4]:continue
    for r in left[s[3],t[3]]:
     B=score+r[2]+s[2]+t[2]
     if B in range(216,337,6):row.add((r,s,t))
  faces.append(row)
 while True:
  eligible=set(q for f in faces for r in f for q in r)
  D=[[item for item in bag if set(item[2])<=eligible] for bag in donors]
  have=set(q for bag in D for _,_,x in bag for q in x)
  F=[{x for x in bag if set(x)<=have} for bag in faces]
  stable=all(len(a)==len(b) for a,b in zip(donors,D)) and all(len(a)==len(b) for a,b in zip(faces,F))
  donors,faces=D,F
  if stable:break
 c=json.loads(certificate.read_text());assert c['donors']==sum(map(len,donors)) and c['faces']==sum(map(len,faces))
 if c.get('empty'):
  assert not all(donors) or not all(faces)
  return f'empty role or root row on root {d},{i}'
 y={tuple(t):v for t,v in c['token_prices']};deg={int(t):v for t,v in c['degree_prices'].items()}
 a=c['scale'];point=sum(max(a*w-deg[g]-sum(y.get(q,0) for q in x) for g,w,x in D) for D in donors)
 rows=sum(max(sum(y.get(q,0) for q in x) for x in F) for F in faces)
 total=point+rows+a*W+sum((ns[g]-(g==d))*v for g,v in deg.items())
 assert total==c['upper']
 if strict:assert total<a*floor
 return f'root {d},{i} port groups {c["donors"]} compatible labeled root rows {c["faces"]} integer upper {total} threshold {floor*a}'
def main():
 profiles={i:n for i,v,n in cases()}
 for j in sys.argv[1:]:
  folder=here/j;cid=int(folder.name.split('_')[0][6:])
  for file in sorted(folder.glob('root*.json')):
   import os
   floor=int(os.getenv('SUNFLOWER_GLOBAL_FLOOR','11940'));cert=json.loads(file.read_text())
   if cert.get('open') and cert['upper']>=floor*cert['scale']:continue
   out=file.with_suffix('.verified' if floor==11940 else f'.verified_f{floor}')
   if not out.exists():
    line=replay(folder/f'ports{file.stem[4:]}.txt',file,profiles[cid],floor=floor);out.write_text(line+'\n');print(cid,line,flush=True)
if __name__=='__main__':main()
