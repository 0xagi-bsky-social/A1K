"""Check trace covers after fixing the number of rows wholly outside a maximum core."""
import json
import os
import sys
from pathlib import Path
from itertools import combinations
P = Path(__file__).resolve().parent
os.environ['SUNFLOWER_CASE_DIR'] = str(P)
sys.path.insert(0, str(P.parent.parent / 'overlap2'))
N=int(os.environ.get('CAP_ENDPOINT','28'))
P=Path(os.environ.get('CAP_CASE_DIR',str(P))).resolve()
os.environ['SUNFLOWER_CASE_DIR']=str(P)
from trace_cover import price, problem, seek


def matrix(h, m, empty):
    vals = problem(h,N,info=True,empty=empty)
    if len(vals)==2:
        return [],[], 'score'
    cap, terms, ts = vals
    if empty and 0 not in ts:
        return [],[], 'empty'
    if not empty:
        return cap, terms, 'regular'
    i = ts.index(0)
    if cap[i]<empty:
        return [],[], 'empty'
    # Remove exactly e fixed empty traces from every inequality, paying e separately.
    terms1=[]
    for js,b in terms:
        if i in js:
            if b<empty:
                return [],[], 'empty'
            js=tuple(j for j in js if j!=i)
            b-=empty
        if js:terms1.append((js,b))
    cap[i]=0
    return cap,terms1,'regular'


def run(m,check):
    cfg=json.loads((P / f'orbits{m}.json').read_text())
    first=json.loads((P / f'core_covers{m}_{N}.json').read_text())
    out={}
    dst=P / f'empty{m}.json'
    saved=json.loads(dst.read_text()) if check else None
    for j,(group,baseline) in enumerate(zip(cfg,first,strict=True)):
        if baseline['upper'] < (N-m)*100000: continue
        h=group['rows']
        for empty in range(m+1):
            cap,terms,status=matrix(h,m,empty)
            key=f'{j},{empty}'
            y=saved[key]['y'] if check else seek(cap,terms) if cap else []
            bound=price(cap,terms,y) + (empty if status=='regular' else 0)*100000
            out[key]=dict(status=status,y=y,upper=bound)
    if check:assert out==saved
    else:dst.write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('m',m,'survivors',[(k,v['upper']//100000) for k,v in out.items() if v['upper']>=(N-m)*100000],flush=True)

if __name__=='__main__':
    for m in map(int,sys.argv[2:]):run(m,sys.argv[1]=='check')
