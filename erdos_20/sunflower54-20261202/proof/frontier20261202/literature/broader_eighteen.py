"""Transfer the two highest tested eighteen-neighborhood sectors to the point ceiling sixteen."""
from pathlib import Path
import subprocess,json,hashlib,sys
p=Path(__file__).resolve().parent
cat=p.parents[1]/'frontier20261120_push/next/all_links.txt'
grades=list(map(int,sys.argv[1:])) or [13,14]
assert all(13<=d<=16 for d in grades)
for board in (13,14):
    for d in grades:
        serial=0;ids=[]
        for line in cat.open():
            n,*K=map(int,line.split())
            if n!=d:continue
            if max(K).bit_length()<board:ids.append(serial)
            serial+=1
        il=p/f'eighteen{board}_broad_ids{d}.txt';il.write_text(''.join(f'{i}\n'for i in ids))
        gen='/tmp/d2gen19-fast' if board==13 else '/tmp/d2gen14-fast'
        out=p/f'eighteen{board}_m16_d{d}.out'
        with out.open('wb') as f,subprocess.Popen([gen,str(cat),str(d),'18',str(d),'-1','all',str(il)],stdout=subprocess.PIPE)as g,subprocess.Popen(['/tmp/d2-price1819','16','19','18'],stdin=subprocess.PIPE,stdout=f)as price:
            sha=hashlib.sha256();last=b''
            for b in iter(lambda:g.stdout.read(1<<18),b''):sha.update(b);last=(last+b)[-512:];price.stdin.write(b)
            price.stdin.close();assert g.wait()==price.wait()==0
        a=last.splitlines()[-1].decode().split();b=out.read_text().splitlines()[-1].split()
        assert int(a[3])==len(ids) and a[-1]==b[1] and int(b[1])==int(b[3])+int(b[5])and b[-1]=='1'
        result={'board':board,'exact_support':board==14,'max':d,'roots':len(ids),'nodes':int(a[-3]),'marked':int(a[-1]),'open':int(b[5]),'stream_sha256':sha.hexdigest()}
        (p/f'eighteen{board}_m16_d{d}.json').write_text(json.dumps(result)+'\n');print(result,flush=True)
