"""Replay a complete degree-nine or degree-eleven enumeration with the frozen final source."""
import hashlib,json,subprocess,sys
from pathlib import Path
p=Path(__file__).resolve().parent
d=int(sys.argv[1]);assert d in (9,11)
catalogue=p.parents[1]/'frontier20261120_push/next/all_links.txt'
expected=json.loads((p/'twenty_completed.json').read_text())[str(d)]
h=hashlib.sha256();last=b''
args=['/tmp/d2-rebuild-d9d11',str(catalogue),str(d),'20',str(d),'-1','all',str(p/f'twenty_kept{d}.txt')]
with subprocess.Popen(args,stdout=subprocess.PIPE) as proc:
    while block:=proc.stdout.read(1<<19):
        h.update(block);last=(last+block)[-512:]
    assert proc.wait()==0
assert h.hexdigest()==expected['traversal_sha256']
result=dict(degree=d,terminal=last.splitlines()[-1].decode(),old_and_new_stream_sha256=h.hexdigest(),
            current_source=hashlib.sha256((p/'shore20_independent.cpp').read_bytes()).hexdigest(),
            replay_binary=hashlib.sha256(Path(args[0]).read_bytes()).hexdigest())
(p/f'twenty_current_source_replay{d}.json').write_text(json.dumps(result,indent=2)+'\n')
print(result)
