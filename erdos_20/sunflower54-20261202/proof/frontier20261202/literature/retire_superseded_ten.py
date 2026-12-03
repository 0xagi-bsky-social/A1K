"""Retire only the redundant degree-ten precursors after full committed root coverage."""
import json,os,signal,sys
from pathlib import Path
p=Path(__file__).resolve().parent
proof=json.loads((p/'ten_complete.json').read_text())
assert proof['covered']==proof['closed']==proof['domain']==11390 and proof['open_completions']==0
stale={p/'ten_before_thousand.ids',p/'ten_after_thousand.ids',p/'twenty_kept10.txt'}
matches=[]
for cmdline in Path('/proc').glob('[0-9]*/cmdline'):
    try:
        args=[s.decode() for s in cmdline.read_bytes().split(b'\0') if s]
        if len(args)!=8 or args[0] not in ['/tmp/d2-shore-twins-primitive','/tmp/d2-shore-aut','/tmp/d2-shore-list-primitive']:continue
        if args[2:7]!=['10','20','10','-1','all']:continue
        procdir=cmdline.parent;cwd=Path(os.readlink(procdir/'cwd'));last=(cwd/args[7]).resolve()
        if last not in stale and last.parent!=p/'ten_shards':continue
        if (cwd/args[1]).resolve()!=p.parents[1]/'frontier20261120_push/next/all_links.txt':continue
        pid=int(procdir.name)
        matches.append((pid,last.name))
        if '--retire' in sys.argv:os.kill(pid,signal.SIGTERM)
    except (PermissionError,FileNotFoundError,ProcessLookupError,UnicodeDecodeError):continue
print('matching superseded generators',matches,'termination requested','--retire' in sys.argv)
