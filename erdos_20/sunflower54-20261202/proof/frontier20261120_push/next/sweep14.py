"""Checkpoint the finite high-star alignment sweep separately for each central template."""
from catalogue import P,physical
from subprocess import run
from pathlib import Path
import json,sys
def sweep(exe,N,d,V=14,start=0,end=10000):
    out=P/(f'pair{V}_{N}_{d}.jsonl' if start==0 and end==10000 else f'pair{V}_{N}_{d}_{start}_{end}.jsonl')
    saved={a:b for a,b in map(json.loads,out.open())} if out.exists() else {}
    for i,f in enumerate(physical(d)):
        if max(f).bit_length()>=V or i in saved or not start<=i<end:continue
        result=run([exe,str(N),str(d),str(i),'-1'],cwd=P,capture_output=True,text=True,check=True)
        lines=result.stdout.splitlines();fields=lines[-1].split()
        assert fields[:5]==['result',str(N),str(d),str(i),'-1']
        rec=dict(zip(fields[5::2],fields[6::2])) if 'peak' not in fields else {fields[z]:int(fields[z+1]) for z in (5,7,9,11,13,15)}
        with out.open('a') as file:file.write(json.dumps([i,rec],separators=(',',':'))+'\n')
        if int(rec['open']):
            (P/f'pair{V}_{N}_{d}_{i}_sample.txt').write_text('\n'.join(lines[:-1])+'\n')
        print(d,i,rec,flush=True)
if __name__=='__main__':sweep(sys.argv[1],*map(int,sys.argv[2:]))
