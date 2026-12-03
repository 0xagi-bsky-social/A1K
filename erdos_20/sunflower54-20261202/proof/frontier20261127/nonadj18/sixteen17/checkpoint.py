"""Consolidate complete pair reductions, preserving explicit partial counts when work is ongoing."""
from collections import Counter
from pathlib import Path
import ast,sys
H=Path(__file__).resolve().parent
def main():
    charts={}
    for s in (H/'chart_replay.log').read_text().splitlines():
        charts[int(s.split()[2])]=Counter(ast.literal_eval(s.split('adjacent',1)[1].strip()))
    assert set(charts)==set(range(37))
    total=Counter();adj=Counter();outside=Counter();primary=Counter();missing=[]
    per_type={}
    for a in range(37):
        D=H/f'point_{a}';tasks={s.split()[0] for s in (D/'tasks.txt').read_text().splitlines()}
        assert len(tasks)==charts[a]['roles']
        rawsum={}
        for l in tasks:
            raw=(D/l/'results.log').read_text().splitlines()[-1].split()
            stats=dict((raw[i],int(raw[i+1])) for i in range(2,len(raw),2))
            assert stats['empty']==0
            rawsum[l]=stats
            primary.update({'roles':1,'boards':stats['boards'],'layouts':stats['layouts'],'exceptions':stats['open55']})
        f=H/f'checked_{a}.log';checked=set();sub=Counter()
        if f.exists():
            for s in f.read_text().splitlines():
                items=s.split();key=items[0];values={items[i]:int(items[i+1]) for i in range(1,len(items),2)}
                assert key in tasks-checked and values['boards']==rawsum[key]['boards'] and values['layouts']==rawsum[key]['layouts'] and values['initial_upper']==rawsum[key]['total_upper']
                assert values['open_reconstructed']==rawsum[key]['open55']==values['integer_covers']+values['rational_rows']
                checked.add(key);sub.update({'roles':1,'boards':values['boards'],'layouts':values['layouts'],'exceptions':values['open_reconstructed'],'integer':values['integer_covers'],'fractional':values['rational_rows']})
        adj.update(sub)
        for b in range(11):
            raw=H/f'batch_{a}_{b}.log';second=H/f'multiverify_{a}_{b}.log'
            if raw.exists() and raw.stat().st_size and raw.read_text().splitlines()[-1].startswith('summary'):total['initial_noncopairs']+=1
            if second.exists() and second.stat().st_size:total['independent_noncopairs']+=1
        non=H/f'outside_verified_{a}.log'
        if non.exists() and non.stat().st_size:
            v=Counter(ast.literal_eval(non.read_text().split('noncooccurring',1)[1].strip()))
            assert v['pairs']==11 and not v['open']
            outside.update(v)
        else:missing.append((a,'noncooccurring'))
        if checked!=tasks:missing.append((a,','.join(sorted(tasks-checked))))
    print('primary adjacent totals',dict(primary))
    print('independent adjacent totals',dict(adj))
    print('direct noncooccurring census',dict(total))
    print('fully independently verified noncooccurring',dict(outside))
    print('exceptional rational replay',(H/'rational_replay.log').read_text().splitlines()[-1])
    if '--full' in sys.argv:
        assert not missing and primary['roles']==1340 and adj['exceptions']==1178496 and adj['fractional']==547 and outside['pairs']==407
        assert (H/'rational_replay.log').read_text().splitlines()[-1]=='verified all 547'
        print('At order at least 55, a degree-seventeen point excludes every degree-sixteen point.')
    else:print('outstanding type/domain entries',len(missing))
if __name__=='__main__':main()
