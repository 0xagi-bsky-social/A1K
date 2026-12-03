"""Rebuild marked-star and secondary row options in opposite orders and replay each signed price."""
import json,subprocess,tempfile,hashlib,sys
from pathlib import Path
from collections import Counter,defaultdict
from secondary import data
from with_exterior import prune
from price import here,parent,cases,engine
from cut_price import setup
from replay_center import replay
from replay_ports import src,begin,end,code
from prior_limit import cuts

def main(cid,d,sec):
 n,ns=next((n,s) for i,n,s in cases() if i==cid);cnt=ns.copy();cnt[d]-=1
 enc=here/'secondary_edge_assign.cpp';enc.write_text(src[:begin]+code+src[end:]);exe='/tmp/sun_one14_verify_secondary'
 subprocess.run(['g++','-O3','-std=c++20','-DSECONDARY_PRICE',enc,'-o',exe],check=True)
 root=here/f'secondary{cid}_{d}_{sec}';mainroot=here/f'anchor{cid}_{d}';cat=engine(n);raw,attrs=cat['parse']()
 header=setup(raw,attrs,ns,None)[-1];true=set()
 with tempfile.TemporaryFile('w+t') as tmp:
  subprocess.run(['/tmp/sun56_17_join_rows_n27'],input=header,text=True,stdout=tmp,check=True);tmp.seek(0)
  for line in tmp:
   row=tuple(map(int,line.split()));deg=[attrs[v][0] for v in row]
   if sec in deg and d not in deg:true.add(row)
 E={tuple(map(int,l.split())) for l in (root/'lowfaces.txt').read_text().splitlines()}
 assert E==true
 for path in sorted(root.glob('limited*.json')):
  cert=json.loads(path.read_text())
  i=cert['root'][1];primary=mainroot/f'ports{i}.txt';base=mainroot/f'root{i}.json';ports=root/f'port{i}.txt'
  receipt=path.with_suffix('.bound' if cert.get('open') else '.verified')
  if receipt.exists():continue
  with tempfile.TemporaryDirectory() as tmp:
   out=Path(tmp)/'set.txt';subprocess.run([exe,here/'row_flags.txt',root/'inventory.txt',str(d),str(i),out,str(sec)],check=True)
   assert out.read_bytes()==ports.read_bytes()
  prior=replay(primary,base,ns,strict=False);eligible,face_ok=cuts(cid,d,i,ns)
  _,_,W,h,banks=data(ports,sec,attrs);banks=[[z for z in b if eligible(q,z)] for q,b in enumerate(banks)]
  # Independently join the second and third endpoint first at each named root row.
  avail=defaultdict(set)
  for b in banks:
   for g,w,ts,e,sh in b:
    for t in ts:avail[t[:2]].add(t)
  F=[]
  for j,(mask,B) in enumerate(h):
   x,y,z=[k for k in range(n-1) if mask>>k&1];at=defaultdict(list)
   for a in avail[j,x]:at[a[3:]].append(a)
   rr=set()
   for b in avail[j,y]:
    for c in avail[j,z]:
     if c[4]!=b[4]:continue
     for a in at[b[3],c[3]]:
      if B+a[2]+b[2]+c[2] in range(216,337,6):rr.add((a,b,c))
   F.append(rr)
  ext=E.copy()
  while True:
   old=(sum(map(len,banks)),sum(map(len,F)),len(ext))
   keep={t for f in F for r in f for t in r};outer={t for r in ext for t in r}
   banks=[[v for v in b if set(v[2])<=keep and set(v[3])<=outer] for b in banks]
   a={t for b in banks for g,w,ts,e,sh in b for t in ts};w={t for b in banks for g,_,ts,e,sh in b for t in e}
   F=[{r for r in f if set(r)<=a} for f in F];ext={r for r in ext if set(r)<=w}
   if old==(sum(map(len,banks)),sum(map(len,F)),len(ext)):break
  F=[{r for r in f if face_ok(j,r)} for j,f in enumerate(F)]
  assert sum(map(len,banks))==cert['ports'] and sum(map(len,F))==cert['named_faces'] and len(ext)==cert['second_faces']
  if cert.get('empty'):assert not all(F) or not all(banks) or not ext;line='empty compartment'
  else:
   tag={tuple(t):w for t,w in cert['token_prices']};s={int(k):w for k,w in cert['shape_prices'].items()};t={int(k):w for k,w in cert['secondary_prices'].items()};g={int(k):w for k,w in cert['degree_prices'].items()};a=cert['scale']
   cap=a*W+sum(cnt[k]*w for k,w in g.items())
   for b in banks:cap+=max(a*w-g[deg]-sum(tag.get(z,0) for z in ts)-sum(t[z] for z in xs)-sum(s[z]*v for z,v in sh) for deg,w,ts,xs,sh in b)
   for f in F:cap+=max(sum(tag.get(z,0) for z in r) for r in f)
   cap+=sec*max(sum(t[z] for z in r) for r in ext)
   assert cap==cert['upper']
   if not cert.get('open'):assert cap<a*11940
   line=f'integer upper {cap}, required {11940*a}'
  line=f'{cid} root {d},{i}: {prior}; matched two-site port SHA-256 {hashlib.sha256(ports.read_bytes()).hexdigest()}; {len(E)} whole secondary faces; {line}'
  receipt.write_text(line+'\n');print(line,flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
