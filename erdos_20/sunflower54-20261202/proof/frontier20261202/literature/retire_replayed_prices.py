"""Stop only superseded slow pricing diagnostics for which the replacement has recorded a valid first result."""
from pathlib import Path
import json,os,signal
p=Path(__file__).resolve().parent
targets={}
for d in (13,14,16):
    f=p/f'eighteen_broad_fast{d}.jsonl'
    if f.exists() and f.stat().st_size:
        one=json.loads(f.open().readline())
        if one['denominator']>0 and one['cap']==one['numerator']//one['denominator']:
            targets[p/f'eighteen_broad_cert{d}.jsonl']=p/'board_price.py'
if (p/'check_partial_p10.log').read_text().count('checked')>=1 and (p/'partial_p10_trace_ac.log').read_text().count('possible W sites')==2:
    targets[p/'partial_p10_trace.log']=p/'partial_p10_trace.py'
stopped=[]
for proc in Path('/proc').glob('[0-9]*'):
    try:
        stdout=Path(os.readlink(proc/'fd/1'))
        if stdout not in targets:continue
        args=[s.decode() for s in (proc/'cmdline').read_bytes().split(b'\0') if s]
        cwd=Path(os.readlink(proc/'cwd'))
        if len(args)<2 or Path(args[0]).name not in ('python','python3','python3.13') or (cwd/args[1]).resolve()!=targets[stdout]:continue
        os.kill(int(proc.name),signal.SIGTERM);stopped.append((proc.name,stdout.name))
    except (PermissionError,FileNotFoundError,ProcessLookupError,UnicodeDecodeError):continue
print('retired exact superseded diagnostic streams',stopped)
