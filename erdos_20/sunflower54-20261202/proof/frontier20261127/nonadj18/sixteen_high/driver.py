"""The five possible secondary sixteen-links next to a complete 19- or 20-link."""
from pathlib import Path
import sys
H=Path(__file__).resolve().parent
BASE=H.parent
sys.path.insert(0,str(BASE/'sixteen17'))
import anchors,independent,check_charts,check_last,efficient_prices
from supports import shape,aut
from itertools import combinations
types=(30,31,33,34,35)
def targets(d):
    blocks=('10','9') if d==19 else ('10','10')
    roles=[]
    for side,near in enumerate(blocks):
        if side and blocks[0]==near:continue
        n=max(max(e) for e in shape[near])+1;g=aut(near)
        for v in sorted({min(p[i] for p in g) for i in range(n)}):
            roles.append((len(roles),0,near,v,blocks[1-side],sum(v in e for e in shape[near])))
    return roles
def main():
    d=int(sys.argv[1]);stage=sys.argv[2];org=H/f'h{d}'
    if stage=='input':
        (org/'target_degree.txt').write_text(f'{d}\n')
        rows=targets(d);(org/'mobile_roles.txt').write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
        for name in ('9','10'):
            f=org/f'orient_{name}.txt'
            if not f.exists():f.symlink_to(BASE/f.name)
        anchors.H=org;anchors.ROLEFILE=org/'mobile_roles.txt';anchors.REUSE=BASE/'sixteen17';sys.argv=['',*map(str,types)];anchors.main()
    if stage=='charts':
        independent.H=org;independent.MOBILE_ROLES=org/'mobile_roles.txt';independent.MOBILE_DEGREE=d
        independent.inspect_case=check_charts.only;independent.import_seventeen()
        for a in types:independent.anchored(a)
    if stage=='prices':
        efficient_prices.THIS=org;efficient_prices.fast17.tight.TARGET=d;sys.argv=['','--final',*map(str,types)];efficient_prices.main()
    if stage=='rational':
        check_last.H=org;check_last.MOBILE_DEGREE=d
        total=0
        for i in types:
            n=check_last.check(i);total+=n;print('fixed',i,'rational',n)
        print('total',total)
if __name__=='__main__':main()
