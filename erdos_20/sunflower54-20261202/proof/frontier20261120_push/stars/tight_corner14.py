"""Combine dense-nine pruning, corner-star orbit reduction and exact completion prices."""
from overlap_stars import H,extend,orbit_key,realize
from dense_ban import apply
from collections import defaultdict
import json,sys,time
def scan(check):
    D=json.loads((H/'overlap_14.json').read_text())
    base=json.loads((H/'banprice_14.json').read_text())
    closed=asc=unbounded=0;remaining=[];actual=0
    for key,b in base.items():
        if b[0]!='price' or b[1]<57:continue
        i,j=map(int,key.split('-'));h,e,d,opts=D[i];col=opts[j];f=realize(h,e,col);actual+=1
        oldfile=H/f'bound_corner_14_{i}_{j}.json'
        if oldfile.exists() and json.loads(oldfile.read_text())['live']==0:closed+=1;continue
        path=H/f'tight14_{i}_{j}.json'
        if check or not path.exists():
            old=json.loads(path.read_text()) if check else None
            if check:loc=old['corner'];rows,ok=extend(h,e,d,col,loc,f);assert ok
            else:
                opts=[]
                for loc in sorted(range(4),key=lambda q:-sum(q in [t for t in range(4) if x>>t&1] for x in f)):
                    rows,ok=extend(h,e,d,col,loc,f,200)
                    if ok:
                        opts.append((len(rows),loc,rows))
                        if len(rows)<=100:break
                if not opts:unbounded+=1;remaining.append((key,'large orbit'));continue
                _,loc,rows=min(opts)
            orbits=defaultdict(list)
            for r in rows:orbits[orbit_key(r,col)].append(r)
            rec=[];alive=0
            for a,g in enumerate(orbits.values()):
                rep=min(g);pre=old['certs'][a][-1] if check else None
                out=apply(d,f+rep,14,pre[-1] if pre and pre[0]=='price' else None)
                rec.append([len(g),list(rep),out]);alive+=out[0]=='price' and out[1]>=57
            obj=dict(corner=loc,raw=len(rows),orbits=len(orbits),open=alive,certs=rec)
            if check:assert obj==old
            else:path.write_text(json.dumps(obj,separators=(',',':'))+'\n')
        data=json.loads(path.read_text());asc+=data['orbits']
        if data['open']:remaining.append((key,data['open']))
        else:closed+=1
        print(key,data['raw'],data['orbits'],'open',data['open'],flush=True)
    print('screened',actual,'closed',closed,'representatives',asc,'large',unbounded,'remaining',remaining,flush=True)
if __name__=='__main__':scan(sys.argv[1]=='check')
