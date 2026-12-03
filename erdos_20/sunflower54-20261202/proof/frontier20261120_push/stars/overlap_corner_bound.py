"""Complete one corner of an unresolved marked overlap family and reprice every extension."""
from overlap_stars import H,extend,realize
from dense_complete import bound_rows
from pathlib import Path
import sys,json
def run(n,i,j,cap,replay):
    dom=json.loads((H/f'overlap_{n}.json').read_text());h,e,d,opts=dom[i];sh=opts[j];f=realize(h,e,sh)
    path=H/f'bound_corner_{n}_{i}_{j}.json'
    old=json.loads(path.read_text()) if path.exists() else None
    if old:
        loc=old['corner'];models,ok=extend(h,e,d,sh,loc,f);assert ok
    else:
        by=[]
        for loc in sorted(range(4),key=lambda loc:sum((x&15).bit_count()==2 and (x>>loc)&1 for x in f),reverse=True):
            models,ok=extend(h,e,d,sh,loc,f,cap)
            if ok:
                by.append((len(models),loc,models))
                if len(models)<=50:break
        if not by:
            print('all corners have at least',cap,'models',flush=True);return
        _,loc,models=min(by)
    rec=[];alive=0
    for k,a in enumerate(models):
        proof=old['cases'][k][-1] if replay else None
        if replay:assert old['cases'][k][0]==list(a)
        v,pr=bound_rows(d,f+tuple(a),n,proof)
        alive+=v>=57;rec.append([list(a),v,pr])
    obj=dict(corner=loc,cases=rec,live=alive)
    if replay:assert obj==old
    else:path.write_text(json.dumps(obj,separators=(',',':'))+'\n')
    print(i,j,'corner',loc,'models',len(models),'open',alive,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:5]),sys.argv[5]=='check')
