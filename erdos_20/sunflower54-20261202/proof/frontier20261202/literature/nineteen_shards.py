"""Deterministic generation/price streams and per-shard terminal receipts for nineteen-row neighborhoods."""
from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
d,worker,num=map(int,sys.argv[1:4])
generator=sys.argv[4] if len(sys.argv)>4 else '/tmp/d2gen13'
first_chunk=int(sys.argv[5]) if len(sys.argv)>5 else 0
last_chunk=int(sys.argv[6]) if len(sys.argv)>6 else 10000
label=sys.argv[7] if len(sys.argv)>7 else ''
assert label in ('','_tail','_end')
target=int(sys.argv[8]) if len(sys.argv)>8 else 19
graph_cap=int(sys.argv[9]) if len(sys.argv)>9 else 19
assert graph_cap in (18,19) and (graph_cap==19 or target==18)
assert target in (18,19)
prefix='nineteen' if target==19 else 'eighteen'
price_binary='/tmp/d2-price-nineteen' if target==19 else '/tmp/d2-price1819'
price_args=[price_binary,'14',str(graph_cap)]+(['18'] if target==18 else [])
ids=list(map(int,(p/f'{prefix}13_ids{d}.txt').read_text().split()))
if d==10:ids.remove(1)
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
sector=f'{prefix}13_m14_d{d}'+('' if graph_cap==19 else '_g18')
outdir=p/f'{sector}{label}';outdir.mkdir(exist_ok=True)
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
for n in range(0,len(ids),64):
    if not first_chunk<=n//64<last_chunk:continue
    if (n//64)%num!=worker:continue
    part=ids[n:n+64];base=f'{part[0]}-{part[-1]}';receipt=outdir/(base+'.json')
    if receipt.exists():continue
    idfile=outdir/(base+'.ids');idfile.write_text(''.join(f'{i}\n' for i in part))
    saved=outdir/(base+'.out')
    with saved.open('wb') as fileout,subprocess.Popen([generator,str(catalogue),str(d),str(target),str(d),'-1','all',str(idfile)],stdout=subprocess.PIPE) as gen,subprocess.Popen(price_args,stdin=subprocess.PIPE,stdout=fileout) as price:
        sha=hashlib.sha256();last=b''
        while block:=gen.stdout.read(1<<17):
            sha.update(block);last=(last+block)[-1024:];price.stdin.write(block)
        price.stdin.close();assert gen.wait()==price.wait()==0
    a=last.splitlines()[-1].decode().split();assert a[:3]==['degree',str(d),'roots'] and int(a[3])==len(part),a
    with saved.open('rb') as stream:
        b=stream.readlines()[-1].decode().split()
    assert b[::2]==['witnesses','closed','open','finished_input'] and b[1]==a[-1] and b[-1]=='1',b
    assert int(b[3])+int(b[5])==int(b[1])
    data=dict(roots=part,nodes=int(a[-3]),generated=int(a[-1]),open=int(b[5]),stream_sha256=sha.hexdigest(),output_sha256=digest(saved),generator_sha256=digest(Path(generator)),price_sha256=digest(Path(price_binary)))
    receipt.write_text(json.dumps(data)+'\n')
    print(base,'nodes',data['nodes'],'families',data['generated'],'open',data['open'],flush=True)
