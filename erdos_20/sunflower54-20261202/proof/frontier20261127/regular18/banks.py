"""Write the retained physical links for a relaxation that allows every maximum weight."""
from pathlib import Path
import subprocess,os,json,sys
p=Path(__file__).resolve().parent
shore=p.parent/'shore18'; prior=json.loads((shore/'admissible_roots.json').read_text()); out=p/'banks';out.mkdir(exist_ok=True)
cases=sys.argv[1:] or sorted(prior,key=lambda k:len(prior[k]))
for case in cases:
    prev=set(prior[case]);local={int(x.split()[2]) for x in (p/f'case_{case}.log').read_text().splitlines() if x.startswith('candidate')}
    allowed=out/f'max_{case}.txt';allowed.write_text(' '.join(map(str,sorted(prev&local)))+'\n')
    target=out/f'inv_{case}.txt'
    if target.exists():continue
    pending=target.with_suffix('.pending')
    cmd=['/tmp/sun18_saturate_bank_n27',p/'row_flags.txt',shore/f'allowed_{case}.txt',allowed,'741']
    data=subprocess.check_output(cmd,text=True,env=dict(os.environ,SUNFLOWER_RETAINED_BANK=str(pending)))
    assert data.splitlines()[-1].startswith('complete 1')
    pending.replace(target);target.with_suffix('.log').write_text(data)
    count=len(target.read_text().splitlines());print(case,count,flush=True)
