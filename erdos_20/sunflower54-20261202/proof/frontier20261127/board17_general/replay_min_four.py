"""Reconcile and reprice all minimum-four histograms left by the complete tariff pass."""
import collections,gc,json
from pathlib import Path
from twenty_lowmarks import P
import smooth_integer_replay

def main():
    H={tuple(h) for h in json.loads((P/'nineteen_profiles_open.json').read_text()) if h[0]==0 and h[1]>0}
    assert len(H)==84
    out=P/'min_four_verified.jsonl'
    done={tuple(h) for h,r in map(json.loads,out.open())} if out.exists() else set()
    assert done<=H
    def receipt(h,check):
        key=tuple(h);assert key in H-done
        with out.open('a') as f:print(json.dumps([h,check],separators=(',',':')),file=f)
        done.add(key);print(len(done),h,check,flush=True)
    h=(0,3,1,0,0,0,0,0,0,1,1,13)
    if h not in done:receipt(h,['grouped',*smooth_integer_replay.run(h,13)])
    for typ in ('marks','color','exception','deep_exception','graph','combined','plus'):
        dat=None
        if typ in ('marks','color','combined'):
            import nineteen_marks as marks,nineteen_color as color,nineteen_combined as comb
            marks.model=marks.__dict__['_uncached_base'] if '_uncached_base' in marks.__dict__ else marks.model
            if typ=='marks':marks._uncached_base=marks.model
            for p in sorted(P.glob(f'nineteen_{typ}_*_*.jsonl')):
                for h,r in map(json.loads,p.open()):
                    if tuple(h) not in H-done or r[0]!='closed':continue
                    if dat is None:dat=({'marks':marks.data,'color':color.load,'combined':comb.load}[typ])()
                    if typ=='color':marks.model=color.model
                    val=comb.run(h,dat,r[-1]) if typ=='combined' else marks.run(h,dat,r[-1])
                    assert val[:-1]==r[:-1] and val[-3]<0
                    receipt(h,[typ,*val[1:-1]])
        elif typ=='graph':
            from nineteen_graph56 import ns,parse
            for f in P.glob('nineteen_graph_*_*.jsonl'):
                for h,c in map(json.loads,f.open()):
                    if tuple(h) not in H-done or c.get('open'):continue
                    if dat is None:dat=parse()
                    n=[0,0,0]+h;L,U,G,R,it=ns['prepare'](*dat,n,20)
                    assert c['counts']==n and c['floor']==L and len(G)==c['groups'] and len(R)==c['rows'] and it==c['trim_passes']
                    if c.get('empty_degrees'):
                        assert set(c['empty_degrees'])==set(U)-{d for d,w,t in G};receipt(h,['graph-empty',*c['empty_degrees']]);continue
                    ys={int(t):v for t,v in c['price'].items()};scale=c['scale'];assert scale>0
                    row=min(sum(ys[t] for t in rr) for rr in R);caps={d:max(scale*w+sum(ys[t] for t in tt) for g,w,tt in G if g==d) for d in U}
                    paid=sum(n[d]*v for d,v in caps.items())-56*row;assert row==c['row_floor'] and paid==c['upper'] and paid<L*scale
                    receipt(h,['graph',len(G),len(R),paid-L*scale,scale])
        else:
            from generic_exception_sweep import make
            from nineteen_graph56 import parse
            from exception_plus_price import run as plus
            from twenty_lowmarks import Q
            fn={'exception':'nineteen_exception_results','deep_exception':'nineteen_deep_exception','plus':'nineteen_plus_results'}[typ]+'.jsonl'
            for h,cut,success in map(json.loads,(P/fn).open()):
                if tuple(h) not in H-done or not success:continue
                if typ=='plus':
                    if dat is None:dat=parse(),json.loads((P/'flag_to_token.json').read_text()),[tuple(map(int,l.split())) for l in (Q/'next/tokens.txt').open()]
                    assert plus(h,cut,dat,True)
                else:assert make(h,cut,0,True)
                receipt(h,[typ,cut])
        del dat;gc.collect()
    assert done==H,sorted(H-done)
    print('all 84 minimum-four histograms excluded',flush=True)
if __name__=='__main__':main()
