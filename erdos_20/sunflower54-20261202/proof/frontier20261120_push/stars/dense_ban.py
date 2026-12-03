"""Literal eight- and nine-clique compatibility cuts for an overlap neighborhood."""
from overlap_cases import H,positions,realize
from dense_complete import bound_rows,opt
from itertools import combinations
from functools import cache
from collections import Counter,defaultdict
import sys,json,time
sys.path.insert(0,str(H.parent/'dense'))
from joint import td,canonical
def degree_signature(f):
    sites=0
    for r in f:sites|=r
    return tuple(sorted(sum(r>>p&1 for r in f) for p in positions(sites)))
types=defaultdict(list)
for i,h in enumerate(td.TYPES):types[degree_signature(h)].append(i)
@cache
def forbidden(f):
    deg=degree_signature(f);options=types.get(deg)
    if not options:raise ValueError(('unclassified nine',f,deg))
    if all(x not in (3,6) for x in options):return True
    if all(x in (3,6) for x in options):return False
    sites=sorted(set(p for r in f for p in positions(r)))
    compact=tuple(sum((r>>p&1)<<j for j,p in enumerate(sites)) for r in f)
    value=canonical(compact)
    assert value in [td.TYPES[j] for j in options]
    return value not in (td.TYPES[3],td.TYPES[6])
@cache
def cliques(f,n):
    adj=[sum(1<<j for j,z in enumerate(f) if j!=i and (r&z).bit_count()>=2) for i,r in enumerate(f)]
    vals=[]
    def aux(mask,rest):
        if mask.bit_count()==n:vals.append((mask,tuple(f[j] for j in positions(mask))));return
        while rest.bit_count()>=n-mask.bit_count():
            b=rest&-rest;rest^=b;aux(mask|b,rest&adj[b.bit_length()-1])
    aux(0,(1<<len(f))-1);return vals
def refine(f,R,eq,caps):
    nine=cliques(f,9)
    if any(forbidden(tuple(sorted(a))) for _,a in nine):return False
    eight=cliques(f,8);used=max(f).bit_length()
    for j,t in enumerate(R):
        if not caps[j]:continue
        mask=sum(1<<i for i,r in enumerate(f) if (r&t).bit_count()>=2)
        if any(m&mask==m for m,_ in nine):caps[j]=0;continue
        y=t|(((1<<(4-t.bit_count()))-1)<<used)
        for m,cl in eight:
            if m&mask==m and forbidden(tuple(sorted((*cl,y)))):
                caps[j]=0;break
    return True
def apply(d,f,n,cert=None):
    R,eq,cap,need=bound_rows(d,f,n,return_model=True)
    if not refine(f,R,eq,cap):return ['nine']
    v,cert,_=opt(R,eq,cap,cert)
    return ['price',v+len(f),cert]
def run(n,check):
    D=json.loads((H/f'overlap_{n}.json').read_text());file=H/f'banprice_{n}.json'
    base=H/f'overlap_price_{n}_global15.json'
    for turn in range(5):
        try:prices=json.loads(base.read_text());break
        except json.JSONDecodeError:
            if turn==4:raise
            time.sleep(.1)
    book=json.loads(file.read_text()) if file.exists() else {}
    seen=dead=0;left=[]
    for key,r in prices.items():
        if r[0]!='open':continue
        seen+=1
        if check or key not in book:
            i,j=map(int,key.split('-'));h,e,d,opts=D[i];f=realize(h,e,opts[j])
            old=book.get(key);out=apply(d,f,n,old[-1] if check and old[0]=='price' else None)
            if check:assert old==out
            else:book[key]=out;file.write_text(json.dumps(book,separators=(',',':'))+'\n')
        if book[key][0]=='nine' or book[key][1]<57:dead+=1
        else:left.append(key)
    print('screened roots',len(prices),'tried',seen,'closed',dead,'left',len(left),left[:15],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),sys.argv[2]=='check')
