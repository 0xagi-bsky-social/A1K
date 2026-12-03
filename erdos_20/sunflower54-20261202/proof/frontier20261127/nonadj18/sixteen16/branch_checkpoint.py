"""Track which complete pairs have both coverage of marks and ordinary checked prices."""
from pathlib import Path
from collections import Counter
import ast,re,sys
H=Path(__file__).resolve().parent
S=set(range(37))-{0,1,29,32,36}
def pair(a,b):return tuple(sorted((a,b)))
def split_domain():
    all_=set();verified=set();stats=Counter()
    for a in range(37):
        mobile=set(x for x in S if a not in S or x>=a);all_.update(pair(a,b) for b in mobile)
        ch=H/f'chart_valid_{a}.log';fr=H/f'fractional_valid_{a}.log';rep=H/f'checked_{a}.log'
        if not ch.exists() or not ch.stat().st_size or not fr.exists() or not fr.stat().st_size or not rep.exists():continue
        facts={int(y.split()[0]):int(y.split()[1]) for y in (H/f'mobile_roles_{a}.txt').read_text().splitlines()}
        assert set(facts.values())==mobile
        D=H/f'point_{a}';ts={s.split()[0] for s in (D/'tasks.txt').read_text().splitlines()}
        cs={};fx=set()
        fraction=fr.read_text().splitlines()
        if not fraction or not fraction[-1].startswith(f'verified {a} '):continue
        for l in fraction[:-1]:
            v=l.split();assert v[0]=='unresolved';fx.add(facts[int(v[2].split('_')[1])])
        fstats=Counter(ast.literal_eval(fraction[-1].split(maxsplit=2)[2]))
        for l in rep.read_text().splitlines():
            s=l.split();tag=s[0];assert tag not in cs
            x={s[k]:int(s[k+1]) for k in range(1,len(s),2)}
            raw=(D/tag/'results.log').read_text().splitlines()[-1].split();rv={raw[i]:int(raw[i+1]) for i in range(2,len(raw),2)}
            assert x['boards']==rv['boards'] and x['layouts']==rv['layouts'] and x['initial_upper']==rv['total_upper'] and x['open_reconstructed']==rv['open55']==x['integer_covers']+x['rational_rows']
            assert x.get('forced_intersecting',0)==rv['empty'];cs[tag]=x
        assert set(cs)==ts
        coverage=ast.literal_eval(ch.read_text().strip().split('adjacent ')[1])
        assert coverage['roles']==len(cs) and coverage['boards']==sum(x['boards'] for x in cs.values()) and coverage['layouts']==sum(x['layouts'] for x in cs.values())
        assert fstats['certificates']+fstats['unresolved']==sum(x['rational_rows'] for x in cs.values())
        for x in cs.values():stats.update(x)
        stats['certified_fractional']+=fstats['certificates'];stats['roles']+=len(ts);stats['completed_sources']+=1
        verified.update(pair(a,b) for b in mobile-fx)
    assert len(all_)==688
    print('split sources audited',dict(stats),'closed pair types',len(verified),'of',len(all_))
    return verified
def long_domain():
    out=set();P=H/'long_marks';log=P/'all_charts.log'
    if not log.exists():return out
    sources={int(l.split()[2]):ast.literal_eval(l.split('adjacent ')[1]) for l in log.read_text().splitlines()}
    low={}
    for a,cs in sources.items():
        D=P/f'point_{a}';known={s.split()[0] for s in (D/'tasks.txt').read_text().splitlines()};r=(P/f'checked_{a}.log').read_text().splitlines();seen=set();t=Counter()
        for l in r:
            z=l.split();assert z[0] not in seen;seen.add(z[0]);x={z[i]:int(z[i+1]) for i in range(1,len(z),2)}
            assert x['rational_rows']==0 and x['open_reconstructed']==x['integer_covers'];t.update(x)
        assert known==seen and cs['roles']==len(seen) and cs['boards']==t['boards'] and cs['layouts']==t['layouts']
        low[a]=set(int(s.split()[1]) for s in (P/f'mobile_roles_{a}.txt').read_text().splitlines())
    if low.get(29)=={0,1}:out|={(0,29),(1,29)}
    gl=(H/'graph_check.log').read_text()
    for a in (0,1):
        for b in (32,36):
            assert str((a,b)) in gl;out.add((a,b))
    t=H/'twins';f=H/'fast_five.log'
    if f.exists():
        for l in f.read_text().splitlines():
            key,rest=l.split(' ',1);a,b,k=map(int,key.split('_'));assert k==5
            vals=ast.literal_eval(rest.split(' elementary')[0])
            if b in low.get(a,set()) and not vals.get('unresolved',0):out.add((a,b))
    for a,b in [(29,29),(29,32),(29,36),(32,32),(32,36),(36,36)]:
        f=t/f'replay_{a}_{b}_1.log'
        if f.exists() and f.stat().st_size:
            s=f.read_text().strip();assert s.startswith(f'verified {a}_{b}_1 ')
            if "'open'" not in s:out.add((a,b))
    return out
def main(full=False):
    z=split_domain();e=long_domain();print('long or connected pairs closed',len(e),'of 15',sorted(e));z.update(e)
    missing={pair(a,b) for a in range(37) for b in range(a,37)}-z
    print('all positive-codegree physical pair types closed',len(z),'of 703','unresolved count',len(missing))
    print('unresolved',sorted(missing))
    if full:
        assert not missing and (H/'ALL_NONADJACENT.log').read_text().splitlines()[-1]=='At order at least 55, any two degree-sixteen points occur together in a member.'
        print('At order at least 55, at most one ground point has degree sixteen or higher.')
if __name__=='__main__':main('--full' in sys.argv)
