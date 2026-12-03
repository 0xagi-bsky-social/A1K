"""Rebuild all high roots and exclude 55-member extensions on at most thirteen sites."""
from catalogue import P,physical
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
def check(mode):
    records=[]
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'small'
        run(['c++','-std=c++20','-O3',P/'small_high.cpp','-o',exe],check=True)
        for d in range(17,21):
            for idx,f in enumerate(physical(d)):
                if max(f).bit_length()>12:continue
                out=run([exe,'55',str(d),str(idx)],cwd=P,text=True,capture_output=True,check=True)
                lines=out.stdout.splitlines();result=lines[-1].split()
                assert result[:4]==['result','55',str(d),str(idx)]
                assert len(lines)==1 and int(result[result.index('open')+1])==0
                assert int(result[result.index('total')+1])>0
                records.append(result);print(' '.join(result),flush=True)
    log=P/'small13.json'
    if mode=='check':assert records==json.loads(log.read_text())
    else:log.write_text(json.dumps(records,separators=(',',':'))+'\n')
    print('all high root models',len(records),'paired starts',sum(int(t[t.index('total')+1]) for t in records),'open',0,flush=True)
if __name__=='__main__':check(sys.argv[1])
