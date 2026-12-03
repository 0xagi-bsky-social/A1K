import json,os,sys
from pathlib import Path
from secondary_tighten import setup
def main(cid,i,floor):
 os.environ['SUNFLOWER_GLOBAL_FLOOR']=str(floor)
 sec,h,W,ns,H,domains,faces,E,u=setup(cid,i)
 path=H/f'pinned{i}_f{floor}';opts=domains[u];seen=[];unresolved=[]
 for j,fixed in enumerate(opts):
  dest=path/f'star{j}.json'
  if not dest.exists():unresolved.append(j);continue
  c=json.loads(dest.read_text());group=[b if q!=u else [fixed] for q,b in enumerate(domains)]
  extra={r for r in E if set(r)&set(fixed[3])}
  assert len(extra)==c['second_faces'] and sum(map(len,group))==c['ports'] and sum(map(len,faces))==c['named_faces']
  if c.get('empty'):
   assert not all(group) or not all(faces) or not extra
  else:
   a=c['scale'];degree={int(k):v for k,v in c['degree_prices'].items()};sh={int(k):v for k,v in c['shape_prices'].items()};secprice={int(k):v for k,v in c['secondary_prices'].items()};pprice={tuple(k):v for k,v in c['token_prices']}
   v=a*W+sum(ns[k]*v for k,v in degree.items())
   for bag in group:v+=max(w*a-degree[d]-sum(pprice.get(z,0) for z in t)-sum(secprice[z] for z in x)-sum(sh[s]*k for s,k in qshape) for d,w,t,x,qshape in bag)
   for fs in faces:v+=max(sum(pprice.get(z,0) for z in r) for r in fs)
   v+=sec*max(sum(secprice[z] for z in r) for r in extra)
   assert v==c['upper'] and (v>=floor*a)==c['open']
   if c['open']:unresolved.append(j);continue
  seen.append(j);dest.with_suffix('.verified').write_text(f'primary {i} secondary role {j} upper {c.get("upper")} scale {c.get("scale")} strict target {floor}\n')
 z={'case':cid,'primary':i,'threshold':floor,'compulsory_secondary_options':len(opts),'closed':seen,'remaining':unresolved}
 (path/'all.json').write_text(json.dumps(z,separators=(',',':'))+'\n');print(cid,i,len(opts),len(seen),unresolved,flush=True)
if __name__=='__main__':
 for i in map(int,sys.argv[3:]):main(int(sys.argv[1]),i,int(sys.argv[2]))
