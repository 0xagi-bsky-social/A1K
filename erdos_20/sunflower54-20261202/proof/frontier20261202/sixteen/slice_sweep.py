"""Replay complete neighborhood extensions for prescribed fixed slices, regardless of shore weight ties."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,subprocess,sys
from coverage import here,digest
G=here/'unfixed_center';fast=Path('/tmp/d2-price-fast');closed=Path('/tmp/d2-price-closed-row')

def relay(s,t):
    h=hashlib.sha256();tail=b''
    while data:=s.read(1<<17):
        h.update(data);t.write(data);tail=(tail+data)[-4096:]
    t.close();return h.hexdigest(),tail.splitlines()[-1].decode()
def run(k,i):
    roots=here/f'shapes{k}.txt';ids=here/f'slice_id_{i}.txt';out=here/f'slices{k}_{i}.out';receipt=out.with_suffix('.json')
    if receipt.exists():return
    print('begin',k,i,flush=True)
    args=[G,roots,str(k),'20','10','-1','all',ids]
    with subprocess.Popen(args,stdout=subprocess.PIPE) as a,subprocess.Popen([fast,'/dev/stdin','gate'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as b,out.open('wb') as o,subprocess.Popen([closed,'/dev/stdin','gate'],stdin=subprocess.PIPE,stdout=o) as c:
        with ThreadPoolExecutor(max_workers=2) as pool:
            f=pool.submit(relay,a.stdout,b.stdin);g=pool.submit(relay,b.stdout,c.stdin);h1,end1=f.result();h2,end2=g.result()
        assert a.wait()==b.wait()==c.wait()==0
    end3=out.read_text().splitlines()[-1]
    assert end1.startswith(f'degree {k} roots 1 ') and end2.endswith('finished_input 1') and end3.endswith('finished_input 1')
    raw={'source':{str(x):digest(x).hex() for x in [G,fast,closed,roots,ids]},'shape_id':i,'degree':k,'generator':end1,'general_price':end2,'row_price':end3,'sha_streams':[h1,h2,digest(out).hex()]}
    receipt.write_text(json.dumps(raw,indent=2)+'\n')
    print(k,i,end1,end2,end3,flush=True)
if __name__=='__main__':
    for z in sys.argv[1:]:
        k,i=map(int,z.split('/'));run(k,i)
