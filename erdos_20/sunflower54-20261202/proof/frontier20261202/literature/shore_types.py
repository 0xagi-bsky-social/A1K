"""Identify actual unrooted four-family types by complete site individualization."""
import sys,subprocess
from pathlib import Path
from functools import reduce
from operator import or_
p=Path(__file__).resolve().parent
data=[]
for line in (p/sys.argv[1]).read_text().splitlines():
 if line.startswith('witness '):
    words=line.split()
    nums=words[6:] if words[1]=='degree' else words[2:]
    root=list(map(int,nums));assert len(root)==20
    sup=reduce(or_,root,0);keys=[i for i in range(sup.bit_length())if sup>>i&1]
    dense=sorted(sum(1<<j for j,i in enumerate(keys)if e>>i&1)for e in root)
    data.append(' '.join(map(str,[len(keys),*dense])))
r=subprocess.run([sys.argv[2],'20'],input='\n'.join(data),capture_output=True,check=True,text=True)
print(r.stdout,end='')
