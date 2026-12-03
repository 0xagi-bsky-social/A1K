"""Extend a checked support price to every private-point ceiling by exact recosting."""
from pathlib import Path
import json
p=Path(__file__).resolve().parent.parent/'support';prior=p.parents[1]/'frontier20261120_push'/'next'
tokens=[tuple(map(int,l.split())) for l in (prior/'tokens.txt').open()]
for n,cap,cut,fn,oldE,newE in [(55,20,7,'bound_55_20_17_low7.json',546,544),(56,18,6,'bound_56_18_17.json',557,555)]:
    scale,sparse,base=json.loads((p/fn).read_text());y=dict(sparse)
    seq=sorted((i for i,t in enumerate(tokens) if t[0]<=cap),key=lambda i:(tokens[i][0]>cut,i))
    private=len(seq)+1;index=seq.index(tokens.index((1,0,0,0)))+1
    column=y.get(0,0)+y.get(private,0)+y.get(index,0)
    marginal=y.get(private,0)+max(0,scale-column)
    improved=base-12*(oldE-newE)*y.get(private+3,0)
    print(n,'P-private support price numerator at P=2',improved,'increment per private point',marginal,'scale',scale)
    for pmax in (0,1,2,3,4,6):print('P',pmax,'upper',improved+(pmax-2)*marginal,'floor',(improved+(pmax-2)*marginal)//scale)
    if n==55:
        B55=improved;M55=marginal
    else:
        B56=improved;M56=marginal
assert B56+2*M56<29*scale and 2*M56<scale and B56<28*scale
# At t successive degree-two mates followed by a mate of degree >=3:
# final 55-family has 28+t used sites and 2+2t private sites.
assert (B55-28*scale)//(scale-2*M55)==4
# An intermediate 55-family after t degree-two splits uses 27+t sites, P=1+2t.
assert (B55-M55-27*scale)//(scale-2*M55)==9
print('one private at 27: every fresh degree-two chain has at most four steps before a mate of degree at least three')
