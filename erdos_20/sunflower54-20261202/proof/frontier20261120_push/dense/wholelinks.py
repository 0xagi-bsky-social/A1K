"""Couple complete incident-star projection distributions on a single dense root."""
from joint import *
from collections import Counter
STAR=HERE.parent/'stars'

@cache
def roothulls(c,mark,ban):
    root=td.TYPES[c];fixed=root+mark
    tr,eq,caps,need=build(c,mark,ban,False,ambient=18)
    n=len(tr);index={t:i for i,t in enumerate(tr)}
    data=[];groups=[]
    for p in range(4):
        path=STAR/f'root{c}_point{p}.txt'
        if not path.exists() or not path.stat().st_size:continue
        known=Counter(x for x in fixed if x>>p&1);opts=set()
        for line in path.read_text().splitlines():
            complete=Counter(map(int,line.split()))
            if any(complete[t]<v for t,v in known.items()):continue
            remain=complete-known
            if any(t not in index or caps[index[t]]<v for t,v in remain.items()):continue
            opts.add(tuple(sorted((index[t],v) for t,v in remain.items())))
        groups.append((p,sorted(opts)))
    return tr,eq,caps,need,groups

def hull(c,mark,ban,choices=()):
    tr,eq_orig,caps_orig,need,groups_orig=roothulls(c,mark,ban)
    eq=list(eq_orig);caps=list(caps_orig);n=len(tr)
    select=dict(choices)
    groups=[(p,[opts[select[p]]] if p in select else opts) for p,opts in groups_orig]
    # For two chosen points the complete distribution on their common traces must be identical.
    def signature(opt,q):return tuple((i,v) for i,v in opt if (tr[i]>>q)&1)
    while True:
        changed=False
        for j,(p,opts) in enumerate(groups):
            for k,(q,more) in enumerate(groups):
                if j==k:continue
                agreed={signature(o,p) for o in more}
                tmp=[o for o in opts if signature(o,q) in agreed]
                if len(tmp)!=len(opts):changed=True;opts=tmp
            groups[j]=(p,opts)
        if not changed:break
    count=0
    for p,opts in groups:
        if not opts:
            return None,None,None,0,[len(o) for _,o in groups]
        B=len(caps);idxs=list(range(B,B+len(opts)));caps.extend([1]*len(opts))
        eq.append((tuple((i,1) for i in idxs),1));eq.append((tuple((i,-1) for i in idxs),-1))
        cells=defaultdict(list)
        for j,opt in zip(idxs,opts):
            for i,v in opt:cells[i].append((j,-v))
        for i,t in enumerate(tr):
            if not t>>p&1:continue
            row=[(i,1)]+cells[i];eq.append((tuple(row),0));eq.append((tuple((j,-w) for j,w in row),0))
        count+=1
    return tr+[-1]*(len(caps)-n),eq,caps,need+count,[len(o) for _,o in groups]

def run(c,j,replay):
    if j<0:m,b=(),()
    else:
        m,b,_=json.loads((HERE/f'internal_open_{c}_True.json').read_text())[j]
    tr,eq,caps,need,counts=hull(c,tuple(m),tuple(b))
    path=HERE/f'wholelinks_{c}_{j}.json';old=json.loads(path.read_text()) if replay else None
    if tr is None:data=dict(patterns=counts,contradiction=True)
    else:
        val,cert,_=opt(tr,eq,caps,old['dual'] if replay else None)
        data=dict(patterns=counts,variables=len(tr),inequalities=len(eq),dual=cert,bound=val,needed=need,contradiction=val<need)
    if replay:assert data==old
    else:path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print(c,j,counts,data.get('bound'),data.get('needed'),'excluded',data['contradiction'],flush=True)
if __name__=='__main__':
    for j in map(int,sys.argv[3:]):run(int(sys.argv[2]),j,sys.argv[1]=='check')
