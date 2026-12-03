"""Plain-integer replay of selected row/point incompatibility certificates."""
import json,struct,sys
from collections import Counter
from pathlib import Path
H=Path(__file__).resolve().parent
def verify(file):
    data=json.loads(file.read_text());v=data['v'];profile=data['profile'];cap=data.get('cap_degree',16)
    tok=[tuple(map(int,l.split())) for l in (H/f'tokens_{v}.txt').read_text().splitlines()]
    stars=[list(map(int,l.split())) for l in (H/f'stars_{v}.txt').read_text().splitlines()]
    stars=[s for s in stars if s[0]<=cap and (not profile or s[0] in profile)]
    peak=int(file.stem.rsplit('_',1)[1]) if file.stem.startswith('join_minpeak') else None
    row_source=H/f'rows_{v}.bin'
    if file.stem.startswith('join_dis18_n17_'):
        peak=int(file.stem.rsplit('_',1)[1]);row_source=H.parent/'seventeen/rows_max18.bin'
        assert v==17 and data['max_dis']==18 and data['floor']==495
    if file.stem.startswith('join_no20low17_'):
        peak=13
        assert len(profile)==17 and sum(profile)==228 and max(profile)==14 and data.get('max_dis')==19
        upper={d:max(s[1] for s in stars if s[0]==d) for d in set(profile)}
        assert data['floor']==(19836-sum(upper[d] for d in profile)+11)//12
    if file.stem.startswith('join_weight14_'):
        peak=13
        ceiling=int(file.stem.rsplit('_',1)[1])
        stars=[s for s in stars if s[0]!=14 or s[1]<=ceiling]
    if peak is not None:
        def split_ok(s):
            if s[0]<15:return True
            return any(s[0]-1-sum(a//4+a%4 for a in tok[t][1:])>=8 for t in s[3:])
        stars=[s for s in stars if (s[0]!=16 or s[2]) and split_ok(s)]
    rows=[]
    for r in struct.iter_unpack('<HHHH',row_source.read_bytes()):
        deg=[tok[t][0] for t in r]
        if max(deg)>cap or (profile and any(deg.count(d)>profile.count(d) for d in set(deg))):continue
        h=sum(x//4 for t in r for x in tok[t][1:]);e=sum(x%4 for t in r for x in tok[t][1:])
        if peak is not None and (deg.count(16)>1 or 1+h//3+e//2>peak):continue
        if 60+2*(h//3)+e//2-sum(deg)>data.get('max_dis',20):continue
        rows.append(r)
    while rows:
        available={t for r in rows for t in r};stars=[s for s in stars if available.issuperset(s[3:])]
        possible={t for s in stars for t in s[3:]}
        rr=[r for r in rows if possible.issuperset(r)]
        if len(rr)==len(rows):break
        rows=rr
    assert len(stars)==data['stars'] and len(rows)==data['rows']
    y=data['dual'];pr=y[:len(tok)];A,B,C=y[-3:];assert min(A,B,C)>=0
    low=data.get('floor',{16:435,17:461,18:496,19:552}[v])
    bound=A-2*low*B-72*C
    scores={}
    for d,_,special,*ts in stars:
        z=sum(pr[t] for t in ts)+special*A
        scores[d]=min(z,scores.get(d,z))
    def price(r):
        masks=[tok[t][1:] for t in r]
        triple=sum(p//4 for m in masks for p in m);pairs=sum(p%4 for m in masks for p in m)
        assert triple%3==0 and pairs%2==0
        tr=triple//3;dis=60+2*tr+pairs//2-sum(tok[t][0] for t in r)
        return -sum(pr[t] for t in r)-dis*B-tr*C
    if profile:
        if file.stem.startswith('join_no20low17_') and (not rows or set(profile)-set(scores)):
            print(file.stem,'links',len(stars),'rows',len(rows),'a required row or degree is absent',sorted(set(profile)-set(scores)),flush=True)
            return
        assert set(profile)<=set(scores)
        stars_min=sum(scores[d] for d in profile)
    else:
        # Choose any v support degrees summing to the actual 228 incidences.
        layer={0:0}
        for _ in range(v):
            new={}
            for k,c in layer.items():
                for d,z in scores.items():
                    a,b=k+d,c+z
                    if a<=228:new[a]=min(b,new.get(a,b))
            layer=new
        stars_min=layer[228]
    left=stars_min+57*min(map(price,rows))
    assert left>bound,(file.name,left,bound)
    print(file.stem,'links',len(stars),'rows',len(rows),'integer lower',left,'strictly exceeds',bound,flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:verify(H/f'join_{name}.json')
