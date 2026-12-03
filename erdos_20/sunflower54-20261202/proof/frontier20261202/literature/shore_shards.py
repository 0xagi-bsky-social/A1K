"""Checkpoint coverage of high degree-ten roots, storing stream commitments and survivors."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import hashlib,json,re,sys,subprocess
p=Path(__file__).resolve().parent
lower=int(sys.argv[3]) if len(sys.argv)>3 else 2000
upper=int(sys.argv[4]) if len(sys.argv)>4 else 100000
q=p/('ten_shards' if lower==2000 and upper==100000 else f'ten_shards_{lower}_{upper}');q.mkdir(exist_ok=True)
catalog=p.parents[1]/'frontier20261120_push/next/all_links.txt'
allids=[int(s) for s in (p/'twenty_kept10.txt').read_text().split() if lower<=int(s)<upper and int(s)!=1]
worker=int(sys.argv[1]);parts=int(sys.argv[2]);size=128
def relay(source,destination):
 sha=hashlib.sha256();last=b''
 while block:=source.read(1<<19):
  sha.update(block);last=(last+block)[-4096:];destination.write(block)
 destination.close()
 return sha.hexdigest(),last.splitlines()[-1].decode()
for chunk,start in enumerate(range(0,len(allids),size)):
 if chunk%parts!=worker:continue
 ids=allids[start:start+size];tag=f'{ids[0]}-{ids[-1]}'
 receipt=q/(tag+'.json')
 if receipt.exists():continue
 inputs=q/(tag+'.ids');inputs.write_text(''.join(f'{i}\n'for i in ids))
 args=(str(catalog),'10','20','10','-1','all',str(inputs))
 with (q/(tag+'.out')).open('wb') as out, subprocess.Popen(['/tmp/d2-shore-aut',*args],stdout=subprocess.PIPE) as gen, subprocess.Popen(['/tmp/d2-price-fast','/dev/stdin','gate'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as main, subprocess.Popen(['/tmp/d2-price-closed-row','/dev/stdin','gate'],stdin=subprocess.PIPE,stdout=out) as sub:
  with ThreadPoolExecutor(max_workers=2) as pool:
   ra=pool.submit(relay,gen.stdout,main.stdin);rb=pool.submit(relay,main.stdout,sub.stdin)
   a=ra.result();b=rb.result()
  assert gen.wait()==main.wait()==sub.wait()==0
 qout=q/(tag+'.out');c=qout.read_text().splitlines()[-1]
 u=re.fullmatch(r'degree 10 roots (\d+) immediate (\d+) nodes (\d+) witnesses (\d+)',a[1]);assert u and int(u[1])==len(ids),a
 v=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',b[1]);assert v and int(v[1])==int(u[4]),b
 w=re.fullmatch(r'witnesses (\d+) closed (\d+) open (\d+) finished_input 1',c);assert w and int(w[1])==int(v[3]),c
 r=dict(algorithm_id=a[0][:10],root_count=len(ids),terminal=a[1],primary=b[1],secondary=c,raw_sha256=a[0],primary_sha256=b[0],secondary_sha256=hashlib.sha256(qout.read_bytes()).hexdigest(),ids_sha256=hashlib.sha256(inputs.read_bytes()).hexdigest())
 tmp=q/(tag+'.tmp');tmp.write_text(json.dumps(r)+'\n');tmp.replace(receipt)
 print(tag,a[1],b[1],c,flush=True)
