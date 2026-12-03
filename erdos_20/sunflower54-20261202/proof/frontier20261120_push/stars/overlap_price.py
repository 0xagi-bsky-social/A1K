"""Reconstruct all integral completion certificates in the high-overlap row cases."""
from overlap_cases import H,realize
from dense_complete import bound_rows,large
from functools import cache
import json,sys
@cache
def clique(f):return large(f)
def run(n,check,global_cap=None):
    if global_cap is None:global_cap=n
    domains=json.loads((H/f'overlap_{n}.json').read_text())
    path=H/(f'overlap_price_{n}.json' if global_cap==n else f'overlap_price_{n}_global{global_cap}.json')
    book=json.loads(path.read_text()) if path.exists() else {};seen=set();opens=[]
    for k,(h,e,d,opts) in enumerate(domains):
        for j,sh in enumerate(opts):
            f=realize(h,e,sh);key=f'{k}-{j}';seen.add(key)
            old=book.get(key)
            if old is not None and not check:
                if old[0]=='open':opens.append(key)
                continue
            if clique(f)>=10:out=['clique']
            else:
                value,cert=bound_rows(d,f,global_cap,old[2] if check else None)
                out=['open' if value>=57 else 'price',value,cert]
                if value>=57:opens.append(key)
            if check:assert out==old
            else:book[key]=out
        if not check:
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(book,separators=(',',':'))+'\n');tmp.replace(path)
        print(k,len(seen),'open',len(opens),flush=True)
    assert seen==set(book)
    print('final',n,len(seen),len(opens),opens,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2]=='check',int(sys.argv[3]) if len(sys.argv)>3 else None)
