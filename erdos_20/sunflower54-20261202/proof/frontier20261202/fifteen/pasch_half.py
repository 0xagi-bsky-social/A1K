"""Require all six projected complete neighbors of the exceptional eight-link to agree."""
from pathlib import Path
import subprocess,json,sys
here=Path(__file__).resolve().parent;raw=here.parents[1]/'frontier20261120_push/next'
s=(here/'six_half.cpp').read_text().replace('const K half{21,38,56}','const K half{11,21,38,56}').replace('if(d<14||d>15)continue','if(d<12||d>15)continue')
src=here/'pasch_half.cpp';src.write_text(s);exe=src.with_suffix('')
subprocess.run(['g++','-O2','-std=c++20',str(src),'-o',str(exe)],check=True)
for v in (17,18):
    data=here/f'pasch_eight_{v}.jsonl';fl=here/f'pasch_words{v}.txt';rows=[]
    for i,line in enumerate(data.open()):
        row=json.loads(line);assert [a for a,_ in row]==list(1<<j for j in range(6))
        # Recover degrees from the complete original catalogue of row tokens.
        if not rows:
            table=[int(l.split()[0])for l in (raw/'tokens.txt').open()]
        vals=[i]
        for _,w in row:vals.extend([table[w[0][0]],len(w),*(k for a in w for k in a)])
        rows.append(' '.join(map(str,vals)))
    fl.write_text('\n'.join(rows)+'\n')
    with (here/f'pasch_half{v}.log').open('w') as f:
        subprocess.run([exe,str(v),raw/'tokens.txt',raw/'all_links.txt',fl,'1'],stdout=f,check=True)
