"""Price all marked incidences of a specified actual low star, with its rows individually named."""
from collections import Counter,defaultdict
from itertools import permutations
from pathlib import Path
import json,sys
from graph_price import p,parse,matrix,coo_matrix,linprog,np
from anchored_price import pair_graph

def raw_bank(cat,bank):
    out={};types={}
    for line in (p/'row_flags.txt').open():
        v=list(map(int,line.split()));d,i,w,n=v[:4];ts=[];rows=[]
        for j in range(4,len(v),20):
            opts=tuple(sorted(set(tuple(v[k:k+3]) for k in range(j+2,j+20,3))))
            ts.append(types.setdefault((d,v[j+1],opts),len(types)));rows.append(v[j])
        if (d,i) in bank:out[d,i]=(rows,ts,n)
    return out

def ports(rows,tokens,span):
    for y in range(span):
        b=1<<y;seen=[(j,r^b,t) for j,(r,t) in enumerate(zip(rows,tokens)) if r&b]
        yield y,pair_graph(rows,y),seen,tuple(sorted(t for r,t in zip(rows,tokens) if not r&b))
    if span<17:yield span,(),[],tuple(sorted(tokens))

def same_incidence(src,dest):
    return all(bool(src[a][1]&src[b][1])==bool(dest[a][1]&dest[b][1]) for a in range(len(src)) for b in range(a))

def solve_root(case,h,ns,U,phys,rows,raw,target=11940):
    g,i=h;rootRows,ts,span=raw[h];W=sum(attrs[t][1] for t in ts)
    role_count=Counter();anchored_roles=[];role_keys={};edges={}
    for y,shape,es,_ in ports(rootRows,ts,span):
        # Group true twins only when even their ordered edge-to-row data agree up to relabeling.
        canonical=(shape,tuple(x[0] for x in es),tuple(int(bool(es[a][1]&es[b][1])) for a in range(len(es)) for b in range(a)))
        role=role_keys.setdefault(canonical,len(role_keys));role_count[role]+=1 if y<span else 17-span;edges[role]=es;anchored_roles.append((role,shape))
    role_list=sorted(set(anchored_roles));assert sum(role_count.values())==17
    other=list(ns);other[g]-=1;ds=[d for d,n in enumerate(other) if n]
    byrow=defaultdict(set)
    for r in rows:
        for t in set(r)&set(ts):
            a=list(r);a.remove(t);byrow[t].add(tuple(a))
    partner={j:{t for rr in byrow[s] for t in rr} for j,s in enumerate(ts)}
    slots=defaultdict(list)
    for role,shape in role_list:slots[shape].append(role)
    special=defaultdict(dict);base=set()
    slack=sum(ns[d]*v for d,v in U.items())-target
    for d,k,w,_ in phys:
        if not other[d] or U[d]-w+U[g]-W>slack:continue
        rr,tokens,n=raw[d,k]
        for y,shape,observed,rest in ports(rr,tokens,n):
            if shape not in slots:continue
            for role in slots[shape]:
                dest=edges[role]
                for order in permutations(observed):
                    if not same_incidence(order,dest):continue
                    z=tuple(sorted((j,item[2]) for (j,m,rt),item in zip(dest,order)))
                    if any(t not in partner[j] for j,t in z):continue
                    base.add((d,role,w,z,rest))
    ect={t for d,r,w,z,rest in base for t in rest}
    act={x for d,r,w,z,rest in base for x in z}
    ordinary=[r for r in rows if all(t in ect for t in r)]
    named={j:[rr for rr in byrow[s] if all((j,t) in act for t in rr)] for j,s in enumerate(ts)}
    if any(not v for v in named.values()) or set(x[0] for x in base)!=set(ds) or set(x[1] for x in base)!=set(role_count):return {'empty':True}
    idx={}
    def var(k):return idx.setdefault(k,len(idx))
    rr=[];cc=[];vv=[];rhs=[]
    def add(v,b):
        rr.extend([len(rhs)]*len(v));cc.extend(v);vv.extend(v.values());rhs.append(b)
    for d,r,w,z,rest in base:
        v=Counter(var(('x',t)) for t in rest);v.update(var(('a',j,t)) for j,t in z)
        v[var(('g',d))]=-1;v[var(('r',r))]=-1;add(v,-w)
    for row in ordinary:add({var(('x',t)):-k for t,k in Counter(row).items()},0)
    for j,ls in named.items():
        for row in ls:
            z={var(('a',j,t)):-k for t,k in Counter(row).items()};z[var(('f',j))]=1;add(z,0)
    obj={var(('r',r)):k for r,k in role_count.items()};obj.update({var(('g',d)):other[d] for d in ds});obj.update({var(('f',j)):-1 for j in range(g)})
    add(obj,target-W-.25)
    A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),len(idx))).tocsr()
    print('matrix',case,i,len(base),len(ordinary),sum(map(len,named.values())),A.shape,flush=True)
    sol=linprog(np.zeros(len(idx)),A_ub=A,b_ub=rhs,bounds=[(-10000,10000)]*len(idx),method=os.environ.get('SUNFLOWER_LP_METHOD','highs'))
    info={'case':case,'degree':g,'id':i,'weight':W,'ports':len(base),'ordinary_rows':len(ordinary),'named_rows':sum(map(len,named.values())),'open':True}
    if sol.success:
        for scale in (100,10000,1000000):
            value={k:round(scale*sol.x[v]) for k,v in idx.items()}
            x={t:value['x',t] for t in ect};a={(j,t):value['a',j,t] for j,t in act};b={r:value['r',r] for r in role_count}
            floors={j:min(sum(a[j,t] for t in row) for row in ls) for j,ls in named.items()}
            val={d:max(w*scale-b[r]+sum(a[y] for y in z)+sum(x[t] for t in rest) for k,r,w,z,rest in base if k==d) for d in ds}
            low=min(sum(x[t] for t in row) for row in ordinary)
            upper=W*scale+sum(b[r]*k for r,k in role_count.items())+sum(other[d]*v for d,v in val.items())-(55-g)*low-sum(floors.values())
            if upper<scale*target:
                info.update(open=False,total=upper,scale=scale,exterior=x,anchored=[[j,t,v] for (j,t),v in a.items()],role_price=b,outer_min=low,anchor_min=floors,point_caps=val);break
    return info
if __name__=='__main__':
    case=int(sys.argv[1]);ww=int(sys.argv[2]);g=int(sys.argv[3]);cat=parse();attrs=cat[2]
    bank={tuple(map(int,l.split())) for l in (p/'floor545'/f'case{case}_w{ww}.txt').read_text().splitlines()};rootids=set(map(int,(p/'floor545'/f'roots_{case}.txt').read_text().split()))
    raw=raw_bank(cat,bank);ns,U,phys,groups,avail,rows=matrix(case,ww,cat,rootids,bank)
    dest=p/f'literal_{case}_{ww}_{g}';dest.mkdir(exist_ok=True)
    ids=set(map(int,sys.argv[4:])) if len(sys.argv)>4 else {i for d,i in bank if d==g}
    for i in sorted(ids):
        f=dest/f'{i}.json'
        if f.exists():continue
        res=solve_root(case,(g,i),ns,U,phys,rows,raw)
        tmp=f.with_suffix('.tmp');tmp.write_text(json.dumps(res,separators=(',',':'))+'\n');tmp.replace(f);print(case,i,res.get('open'),res.get('total'),flush=True)
