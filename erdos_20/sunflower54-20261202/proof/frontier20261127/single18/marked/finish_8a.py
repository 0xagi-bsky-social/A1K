"""Reconcile every geometrically possible branch of the P10+P8a root at order 55."""
from run import H,TOP,cases,role,sides,vertices
import json
def run():
    src={z.split()[3] for z in (H/'templates.log').read_text().splitlines()}
    replay={z.split()[2] for z in (H/'independent.log').read_text().splitlines()}
    assert src==replay
    opts=cases(1);needed={role(f,mark,q)[0] for v in opts for f,mark in zip(sides(1),v) for q in vertices(f)};assert needed<=replay
    initial=[r for r in (H/'all_1.log').read_text().splitlines() if r.startswith('marks ')]
    secondary=[r for r in (H/'all_1_independent_costs.log').read_text().splitlines() if r.startswith('marks ')]
    assert len(opts)==len(initial)==len(secondary)==9 and initial==secondary
    for j,line in enumerate(initial):
        data=json.loads((H/f'price_1_{j}.json').read_text());assert data['cost']<35*data['den'] and line==f"marks 1 {j} exterior bound {data['cost']} {data['den']} needed 35"
        print('two mark orbit',j,*opts[j],data['cost'],data['den'])
    for i in [0,1]:
        p=json.loads((TOP/f'p10p8a_{i}.json').read_text());g=p['gap'];assert type(g)==int and g>0
        a=(TOP/f'p10p8a_empty_{i}.log').read_text().splitlines();b=(TOP/f'p10p8a_check_{i}.log').read_text().splitlines();assert a==b and a[-1]==f'P10+P8a side {i} integer margin {g}'
        print('empty component',i,'independently recosted',g)
    print('independently duplicated complete rooted pattern tables',len(needed),'of',len(src),'in the common run')
    print('P10+P8a excluded at order 55 on arbitrary support.')
if __name__=='__main__':run()
