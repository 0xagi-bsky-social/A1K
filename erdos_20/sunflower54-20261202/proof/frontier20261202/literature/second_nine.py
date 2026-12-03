"""Treat all nineteen-neighborhood roots with a unique point of degree at least nine."""
from pathlib import Path
import hashlib,json,subprocess,sys
p=Path(__file__).resolve().parent;catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
for d in map(int,sys.argv[1:]):
    ids=[];serial=0
    for line in catalogue.open():
        n,*K=map(int,line.split())
        if n!=d:continue
        if max(K).bit_length()<=13:ids.append(serial)
        serial+=1
    f=p/f'second9_ids{d}.txt';f.write_text(''.join(f'{i}\n'for i in ids))
    gfile=p/f'second9_gen{d}.log';pr=p/f'second9_price{d}.log'
    with gfile.open('wb')as raw,pr.open('wb')as out,subprocess.Popen(['/tmp/d2second9',str(catalogue),str(d),'19','8','-1','all',str(f)],stdout=subprocess.PIPE)as gen,subprocess.Popen(['/tmp/d2-price1819','16','19','19'],stdin=subprocess.PIPE,stdout=out)as price:
        for b in iter(lambda:gen.stdout.read(1<<16),b''):raw.write(b);price.stdin.write(b)
        price.stdin.close();assert gen.wait()==price.wait()==0
    a=gfile.read_bytes().splitlines()[-1].decode().split();b=pr.read_bytes().splitlines()[-1].decode().split()
    assert int(a[3])==len(ids) and a[-1]==b[1] and int(b[1])==int(b[3])+int(b[5]) and b[-1]=='1'
    print('degree',d,'roots',len(ids),'nodes',a[-3],'completions',a[-1],'open',b[5],flush=True)
