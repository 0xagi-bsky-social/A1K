"""Replay grouped exceptional-link separation using only arbitrary-precision integers."""
import json,sys
from twenty_lowmarks import P,Q,B

def run(h,cut,sharp=False,floor=12480):
    folder=P/'exception_cases'/(''.join(chr(65+x) for x in h)+f'_{cut}')
    j=json.loads((folder/(('smooth_sharp' if sharp else 'smooth')+('_'+str(floor) if floor!=12480 else '')+'_cert.json')).read_text())
    assert floor in (12480,12492) and j.get('floor',12480)==floor
    scale=10**8;b=j['mix'];assert type(b) is int and 0<=b<=scale
    prices={tuple(k):p for k,p in j['prices']};assert all(type(p) is int for p in prices.values())
    n={d:z for d,z in enumerate(h,3) if z};assert sum(n.values())==19 and sum(d*z for d,z in n.items())==224
    f=folder/'settings.txt';assert list(map(int,f.read_text().split()))==[cut,0,0,0,*h]
    get=lambda k:prices.get(k,0)
    tok=[tuple(map(int,l.split())) for l in (Q/'next/tokens.txt').open()]
    port={row[0]:row[2] for row in (list(map(int,l.split())) for l in (folder/'exception_ports.txt').open())}
    ceilings={0:0};count=1
    for l in (folder/'exception_rows.txt').open():
        r=list(map(int,l.split()));assert len(r)==4
        excess=sum(B(tok[port[t]]) for t in r)-222;assert excess>=0 and excess%6==0
        paid=sum(get(('T',t)) for t in r)-b*(excess-(12 if sharp and excess>=12 else 0))
        ceilings[0]=max(ceilings[0],paid);count+=1
    for d in n:
        best=None
        for l in (folder/f'exception_stars_{d}.txt').open():
            w,k,*v=map(int,l.split());assert 0<=k<=d
            p=w*scale-sum(get(('T',t)) for t in v[:k])-sum((1 if t>0 else -1)*get(('G',abs(t))) for t in v[k:])
            best=p if best is None else max(best,p);count+=1
        assert best is not None;ceilings[d]=best
    assert ceilings=={int(k):v for k,v in j['caps'].items()}
    n[0]=sum(d*z for d,z in n.items() if d<=cut)
    upper=sum(n[d]*w for d,w in ceilings.items());lower=(12444 if sharp else 12432)*b+floor*(scale-b)
    assert upper-lower==j['margin']<0
    return [count,len(prices),b,upper,lower,upper-lower]
if __name__=='__main__':
    print(run(list(map(int,sys.argv[1].split(','))),int(sys.argv[2]),'--sharp' in sys.argv))
