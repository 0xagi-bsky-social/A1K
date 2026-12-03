"""Freeze the previously excluded ten-link classes before using a second maximum point."""
import json,sys
from pathlib import Path
from nineteen_coverage import GENERAL,zero,expected
ROOT=Path(__file__).resolve().parent
tag=sys.argv[1]
domain=expected(10);ledger=ROOT/f'ninety_{tag}_prerequisites.json'
remaining=ROOT/f'ninety_{tag}_remaining.ids'
if '--create' in sys.argv:
    files=GENERAL[10]
    done=set();parts=[]
    for name in files:
        if not (ROOT/name).exists():continue
        new=(zero(ROOT/name)&domain)-done
        if new:parts.append([name,sorted(new)]);done|=new
    ledger.write_text(json.dumps(parts,separators=(',',':'))+'\n')
    remaining.write_text(''.join(str(i)+'\n' for i in sorted(domain-done)))
done=set()
for name,part in json.loads(ledger.read_text()):
    part=set(part);assert not part&done and part<=zero(ROOT/name);done|=part
todo=set(map(int,remaining.read_text().split()));assert todo.isdisjoint(done) and todo|done==domain
print('stage',tag,'previously excluded',len(done),'remaining',len(todo))
