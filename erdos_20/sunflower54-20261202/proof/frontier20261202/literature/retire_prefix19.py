"""End prefix workers only after their whole designated domain has committed exact terminal receipts."""
from pathlib import Path
import hashlib,json,os,signal,sys
p=Path(__file__).resolve().parent
ready=set()
for d,k in [(9,100),(10,85)]:
    domain=list(map(int,(p/f'nineteen13_ids{d}.txt').read_text().split()))
    if d==10:domain.remove(1)
    needed=set(domain[:64*k]);done=set()
    for f in (p/f'nineteen13_m14_d{d}').glob('*.json'):
        r=json.loads(f.read_text());assert hashlib.sha256(f.with_suffix('.out').read_bytes()).hexdigest()==r['output_sha256']
        done.update(r['roots'])
    print(d,'needed',len(needed),'covered',len(needed&done))
    if needed<=done:ready.add(d)
for proc in Path('/proc').glob('[0-9]*'):
    try:
        args=[s.decode()for s in (proc/'cmdline').read_bytes().split(b'\0')if s]
        if len(args)<5 or Path(args[0]).name not in ('python','python3','python3.13') or args[2] not in [str(d)for d in ready]:continue
        d=int(args[2]);cwd=Path(os.readlink(proc/'cwd'))
        if (cwd/args[1]).resolve()!=p/'nineteen_shards.py' or Path(os.readlink(proc/'fd/1'))!=p/f'nineteen13_m14_d{d}.log':continue
        if args[3:5]!=['0','1'] or len(args)!=(5 if d==9 else 6):continue
        print('retire prefix-only worker',proc.name,d)
        if '--retire' in sys.argv:os.kill(int(proc.name),signal.SIGTERM)
    except (PermissionError,FileNotFoundError,ProcessLookupError,UnicodeDecodeError):continue
