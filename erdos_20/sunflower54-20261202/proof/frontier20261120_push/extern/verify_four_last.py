"""Verify the reduction K20,4 to its sole seven-site exterior orbit."""
from hull_price import P,context,exact
from quick_nineteen import generate
from price_triple_classes import classes
from narrow_price import replay
import json

base=[H for n,k,H,(d,w,b) in map(json.loads,(P/'narrow20_prices.jsonl').read_text().splitlines())
      if (n,k)==(7,4) and b>=33*d]
records=json.loads((P/'fullcaps_20_7_4.json').read_text())
assert len(base)==29 and base==[H for H,ds,c in records]
counts=[0]*4;opens=[]
for i,(H,ds,(d,w,b)) in enumerate(records):
    folder,G,ts,cs=context(i,7,4);assert G==H and replay(len(ts),cs,d,w)==b
    if b<33*d:
        counts[0]+=1;continue
    for h in H:
        cs.append(([j for j,t in enumerate(ts) if (t&h).bit_count()>=2],14-sum((a&h).bit_count()>=2 for a in H)))
    b,d,w,e=json.loads((folder/f'{i}.q13.json').read_text())
    if not e:
        assert b==replay(len(ts),cs,d,w)<33*d
        counts[1]+=1;continue
    pt=generate(i,13,None,folder,H,ts)
    assert b==exact(len(ts),cs,pt,d,w,e)
    if b<33*d:
        counts[2]+=1;continue
    if i==17:
        opens.append((i,H));continue
    cs.append(([j for j,t in enumerate(ts) if t.bit_count()==3],16))
    cut,b,d,w,e=json.loads((folder/f'{i}.triple_hull.json').read_text())[-1]
    assert min(e[-1],default=0)>=0
    tabs=generate(i,cut,None,folder,H,ts)+[classes(ts,cs)]
    assert exact(len(ts),cs,tabs,d,w,e)==b<33*d
    counts[3]+=1
    print(i,'rank cutoff',cut,'intersecting classes',len(tabs[-1][1]),'strict',b,d,flush=True)
assert opens==[(17,[71,75,116,120])] and sum(counts)==28
print('point caps, scalar overlap, high links, exterior triples',counts,'residual',opens,flush=True)
