"""Synchronize two fully embedded stars around a fourteen-neighbor root."""
from tight_corner14 import *
def work(check=False):
    D=json.loads((H/'overlap_14.json').read_text());done=0;live=[]
    paths=sorted(H.glob('tight14_*.json'))
    for path in paths:
        data=json.loads(path.read_text())
        if not data['open']:continue
        _,i,j=path.stem.split('_');i,j=int(i),int(j);h,e,d,opts=D[i];col=opts[j];f=realize(h,e,col)
        first=data['corner']
        for m,(_,chosen,c) in enumerate(data['certs']):
            if c[0]!='price' or c[1]<57:continue
            dest=H/f'double14_{i}_{j}_{m}.json';a=tuple(chosen);base=f+a
            if check or not dest.exists():
                if check:
                    old=json.loads(dest.read_text());pt=old['corner'];more,ok=extend(h,e,d,col,pt,base);assert ok
                else:
                    sets=[]
                    for pt in sorted([q for q in range(4) if q!=first],key=lambda q:-sum(bool(y>>q&1) for y in f)):
                        more,ok=extend(h,e,d,col,pt,base,150)
                        if ok:
                            sets.append((len(more),pt,more))
                            if len(more)<=40:break
                    if not sets:live.append((i,j,m,'budget'));continue
                    _,pt,more=min(sets)
                groups=defaultdict(list)
                for r in more:groups[orbit_key(a+r,col)].append(r)
                out=[];left=0
                for k,g in enumerate(groups.values()):
                    rep=min(g);pr=old['cases'][k][-1] if check else None
                    val=apply(d,base+rep,14,pr[-1] if pr and pr[0]=='price' else None)
                    out.append([len(g),list(rep),val]);left+=val[0]=='price' and val[1]>=57
                obj=dict(corner=pt,models=len(more),orbits=len(out),open=left,cases=out)
                if check:assert obj==old
                else:dest.write_text(json.dumps(obj,separators=(',',':'))+'\n')
            obj=json.loads(dest.read_text());done+=1
            if obj['open']:live.append((i,j,m,obj['open']))
            print(i,j,m,'models',obj['models'],'orbits',obj['orbits'],'open',obj['open'],flush=True)
    print('second corners',done,'live',live,flush=True)
if __name__=='__main__':work(sys.argv[1]=='check')
