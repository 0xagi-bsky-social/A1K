"""Identify the writing process of the already superseded twenty-row trial, never touch any other job."""
import json,os,signal,sys
from pathlib import Path
p=Path(__file__).resolve().parent
assert json.loads((p/'ten_complete.json').read_text())['open_completions']==0
assert json.loads((p/'ten_complete.json').read_text())['covered']==11390
target=p/'twenty_trial10.log'
for task in Path('/proc').glob('[0-9]*'):
    try:
        if Path(os.readlink(task/'fd/1'))!=target:continue
        args=[z.decode() for z in (task/'cmdline').read_bytes().split(b'\0')if z]
        print('trial writer',task.name,args,flush=True)
        if '--retire' in sys.argv:
            assert len(args)>=7 and args[0].startswith('/tmp/d2-') and args[2:7]==['10','20','10','-1','all']
            os.kill(int(task.name),signal.SIGTERM)
    except (FileNotFoundError,ProcessLookupError,PermissionError,UnicodeDecodeError):continue
