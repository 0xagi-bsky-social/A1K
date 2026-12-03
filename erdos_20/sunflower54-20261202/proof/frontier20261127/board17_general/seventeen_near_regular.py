"""Cover every maximum-weight fourteen-star when all seventeen sites have degree at least thirteen."""
from pathlib import Path
from subprocess import run
from sweep import HERE,physical
from coverage import coverage
import json,sys
e=Path('/tmp/sun_vega_conditional_n27');required,done=coverage(56,14);file=HERE/'nearregular56.jsonl';checked={i for i,r in map(json.loads,file.open()) if r['open']==0} if file.exists() else set()
v={int(line.split()[3]) for line in (HERE/'vega4_conditional.log').read_text().splitlines() if line.startswith('result')}
for i in sorted(required-checked-done-v):
    if i in coverage(56,14)[1]:continue
    result=run([str(e),'56','14',str(i),'-1'],cwd=HERE,check=True,capture_output=True,text=True)
    a=result.stdout.splitlines()[-1].split();assert a[:5]==['result','56','14',str(i),'-1'];r={a[j]:int(a[j+1]) for j in (5,7,9,11,13,15)}
    with file.open('a') as f:print(json.dumps([i,r],separators=(',',':')),file=f)
    if r['open']==0:checked.add(i)
    else:(HERE/f'nearregular56_open_{i}.txt').write_text(result.stdout)
    print('root',i,r,'covered',len(coverage(56,14)[1]|v|checked),'required',len(required),flush=True)
print('covered',len(coverage(56,14)[1]|v|checked),'required',len(required),flush=True)
