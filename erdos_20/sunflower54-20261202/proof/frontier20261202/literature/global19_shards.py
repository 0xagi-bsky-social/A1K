"""Stream thirteen-site or exactly-fourteen-site neighborhoods into a peak-aware exterior price."""
from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent
board,d,first,last,stride=map(int,sys.argv[1:6])
replica=sys.argv[6] if len(sys.argv)>6 else ''
assert replica in ('','tail','end')
assert board in (13,14) and d in (9,10,11) and stride>0
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
ids=[]
for line in catalogue.open():
    degree,*root=map(int,line.split())
    if degree==d:ids.append(max(root).bit_length()<=board-1)
ids=[i for i,ok in enumerate(ids) if ok and not(d==10 and i==1)]
generator=('/tmp/d2gen14-global19' if d==10 else '/tmp/d2gen14-fast') if board==14 else '/tmp/d2gen19-fast'
price='/tmp/d2-price-global19'
main=p/f'global19_{board}_{d}'
outdir=main if not replica else p/(main.name+'_'+replica);outdir.mkdir(exist_ok=True)
def hexfile(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
gensha,psha=map(hexfile,(generator,price))
for start in range(first,min(last,(len(ids)+63)//64),stride):
    part=ids[64*start:64*(start+1)];b=outdir/f'{part[0]}-{part[-1]}'
    receipt=b.with_suffix('.json');keep=b.with_suffix('.out');idfile=b.with_suffix('.ids')
    if receipt.exists():continue
    idfile.write_text(''.join(f'{j}\n' for j in part))
    with keep.open('wb')as out,subprocess.Popen([generator,str(catalogue),str(d),'19',str(d),'-1','all',str(idfile)],stdout=subprocess.PIPE)as g,subprocess.Popen([price,'16','19'],stdin=subprocess.PIPE,stdout=out)as pr:
        sha=hashlib.sha256();tail=b''
        for block in iter(lambda:g.stdout.read(1<<17),b''):
            sha.update(block);tail=(tail+block)[-1024:];pr.stdin.write(block)
        pr.stdin.close();assert g.wait()==pr.wait()==0
    a=tail.splitlines()[-1].decode().split()
    with keep.open('rb')as out:
        for line in out:footer=line
    f=footer.decode().split()
    assert a[:4]==['degree',str(d),'roots',str(len(part))]
    assert f[::2]==['witnesses','closed','open','finished_input'] and f[1]==a[-1] and f[-1]=='1'
    assert int(f[1])==int(f[3])+int(f[5])
    r=dict(degree=d,board=board,roots=part,nodes=int(a[-3]),generated=int(f[1]),open=int(f[5]),stream_sha256=sha.hexdigest(),output_sha256=hexfile(keep),generator_sha256=gensha,price_sha256=psha)
    receipt.write_text(json.dumps(r)+'\n')
    if replica and not any((main/f.name).exists()for f in (idfile,keep,receipt)):
        import os
        for f in (idfile,keep,receipt):
            try:os.link(f,main/f.name)
            except FileExistsError:break
    print(start,b.name,r['nodes'],r['generated'],r['open'],flush=True)
