"""Complete each missing or unresolved first-star case and persist its exact outcome."""
from catalogue import P,physical
import json,sys
from subprocess import run
from pathlib import Path
def main(exe,v,n,part,parts):
    rootlist=[(d,i) for d in range((4*n+v-1)//v,21) for i,f in enumerate(physical(d)) if max(f).bit_length()<v]
    for index,(d,i) in enumerate(rootlist):
        if index%parts!=part:continue
        out=P/f'canonical_{v}_{n}_{d}_{i}.json'
        if out.exists():continue
        raw=[]
        for f in P.glob(f'pair{v}_{n}_{d}_*.jsonl'):
            with f.open() as src:
                for line in src:
                    if not line.endswith('\n'):continue
                    j,s=json.loads(line)
                    if i==j:raw.append(s)
        if any(t['open']==0 for t in raw):continue
        res=run([exe,str(n),str(d),str(i),'-1'],cwd=P,text=True,capture_output=True,check=True).stdout.splitlines()
        fields=res[-1].split()
        assert fields[:5]==['result',str(n),str(d),str(i),'-1']
        rec={fields[k]:int(fields[k+1]) for k in (5,7,9,11,13,15)}
        assert all(x['alignments']==rec['alignments'] for x in raw)
        if rec['open']:(P/f'canonical_{v}_{n}_{d}_{i}_open.txt').write_text('\n'.join(res[:-1])+'\n')
        tmp=out.with_suffix('.new');tmp.write_text(json.dumps(rec)+'\n');tmp.replace(out)
        print(d,i,rec,flush=True)
if __name__=='__main__':main(sys.argv[1],*map(int,sys.argv[2:]))
