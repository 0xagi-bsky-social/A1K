"""Reconcile completed finite subproblems against the original maximum-link catalogue."""
from pathlib import Path
import argparse
import json
from replay_max_shore import indices
from check_maxeight import parse

ROOT=Path(__file__).resolve().parent
UNIVERSAL_NINE=['max9_inner_scan.log','inner9_examples_checked.log',
                'global9_select.log','dynamic9_interior.log']

def settled(file):
    text=(ROOT/file).read_text()
    if not text.strip():return set()
    fields=text.splitlines()[0].split()
    if fields[2]=='pool':
        result=set()
        for line in text.splitlines():
            row=line.split();assert len(row)==14
            if row[11]==row[13]=='0':result.add(int(row[1]))
        return result
    return {m for m,(_,_,cut,witness) in parse(text).items() if cut==witness==0}

def plan(name):
    if name=='paired18-9':
        k,board=9,18;files=UNIVERSAL_NINE+['paired18_k9_tail.log','dynamic_8045.log','dynamic18_nine.log']
    elif name=='ambient18-9':
        k,board=9,18;files=UNIVERSAL_NINE+['dynamic_global_nine.log']
    elif name=='ambient17-9':
        k,board=9,17;files=UNIVERSAL_NINE+['inner17_k9.log','dynamic17_nine.log']
    elif name=='shore12-9':
        k,board=9,16;files=UNIVERSAL_NINE+['inner16_k9.log','shore12_general9.log','dynamic12_nine.log']
    elif name=='shore12-10':
        k,board=10,16;files=['max10_inner_scan.log','max10_cap.log','global10_tail_join.log',
                            'twelve_site_H10.log','shore12_general10.log','dynamic_9361.log','dynamic12_ten.log']
    elif name=='ambient18-10':
        k,board=10,18;files=['max10_inner_scan.log','max10_cap.log','global10_tail_join.log',
                            'dynamic_top_ten.log','local10609.log','final_ten_local.log']
    else:raise ValueError(name)
    return k,board,files

def coverage(name):
    k,board,files=plan(name)
    # The catalogue parameter is determined by the number of available
    # labels outside the inner center: board-5. For shore12 this is eleven;
    # every exterior in that test still has the full eighteen-site board.
    required=indices(k,board);todo=set(required);stages=[]
    for f in files:
        answers=settled(f);used=todo&answers;stages.append((f,len(used)));todo-=used
    return required,todo,stages

def receipt(name,create=False):
    k,board,files=plan(name);expected=indices(k,board)
    out=ROOT/(name+'_zero.json')
    if create:
        todo=expected.copy();parts=[]
        for f in files:
            hits=sorted(todo&settled(f));todo.difference_update(hits)
            if hits:parts.append([f,hits])
        assert not todo,sorted(todo)[:15]
        out.write_text(json.dumps(parts,separators=(',',':'))+'\n')
    seen=set()
    for file,ids in json.loads(out.read_text()):
        assert file in files and len(ids)==len(set(ids)) and not seen.intersection(ids)
        assert set(ids)<=settled(file);seen.update(ids)
    assert seen==expected
    return len(seen)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('target');p.add_argument('--require-zero',action='store_true')
    p.add_argument('--write-receipt',action='store_true');p.add_argument('--check-receipt',action='store_true')
    p.add_argument('--residual',type=Path);a=p.parse_args()
    tested,open_cases,stages=coverage(a.target)
    if a.residual:a.residual.write_text(''.join(f'{i}\n' for i in sorted(open_cases)))
    print(a.target,'input',len(tested),'residual',len(open_cases),'new-by-stage',stages)
    if a.require_zero:assert not open_cases,sorted(open_cases)[:15]
    if a.write_receipt or a.check_receipt:print('pinned disjoint class cover',receipt(a.target,a.write_receipt))
