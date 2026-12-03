"""Enumerate complete nineteen-row shores compatible with the sixteen-star and price each one."""
import os,subprocess,sys,json,hashlib
from coverage import here,digest
from slice_sweep import relay
from concurrent.futures import ThreadPoolExecutor

def run(k,i):
    g=here/'pointed19';p=here/f'positive_{k}_{i}.txt';shapes=here/f'shapes19_{k}.txt';ids=here/f'slice_id_{i}.txt';price=here.parent/'literature'/'price_nineteen.cpp';exe='/tmp/d2-price-nineteen'
    stamp=here/f'receipt_shore19_{k}_{i}.json'
    if stamp.exists():return
    print('start',k,i,flush=True)
    env=dict(os.environ,SUNFLOWER_POSITIVE_PATTERNS=str(p));cmd=[g,shapes,str(k),'19','11','-1','all',ids]
    with subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE) as first,subprocess.Popen([exe,'16','19'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as last:
        with ThreadPoolExecutor(max_workers=1) as pool:
            future=pool.submit(relay,first.stdout,last.stdin)
            h=hashlib.sha256();sample=[];total=0;summary=''
            for l in last.stdout:
                h.update(l)
                if l.startswith(b'open '):
                    total+=1
                    if len(sample)<3:sample.append(l.decode().strip())
                if l.startswith(b'witnesses '):summary=l.decode().strip()
            h1,gen=future.result()
        assert first.wait()==last.wait()==0
    z=summary.split();assert gen.startswith(f'degree {k} roots 1 ') and z[-2:]==['finished_input','1'] and int(gen.split()[-1])==int(z[1])==total+int(z[3])
    print(k,i,gen,summary,flush=True)
    stamp.write_text(json.dumps(dict(inputs={str(f):digest(f).hex() for f in [g,p,shapes,ids,price,here.__class__(exe)]},generator=gen,price=summary,streamsha=[h1,h.hexdigest()],examples=sample),indent=2)+'\n')
if __name__=='__main__':
    for a in sys.argv[1:]:run(*map(int,a.split('/')))
