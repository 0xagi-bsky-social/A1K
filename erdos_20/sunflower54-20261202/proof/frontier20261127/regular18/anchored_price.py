"""Distinguish one physical point: count its pair graph roles and price its incident rows separately."""
import os,json,sys
from pathlib import Path
from collections import defaultdict,Counter
from itertools import combinations
from graph_price import p,parse,matrix,shore,linprog,np,coo_matrix
from scipy.sparse import csr_matrix,vstack

def pair_graph(ts,i):
    adj={}
    for r in ts:
        if r>>i&1:
            e=r^(1<<i);x=(e&-e).bit_length()-1;y=e.bit_length()-1
            adj.setdefault(x,set()).add(y);adj.setdefault(y,set()).add(x)
    comps=[];todo=set(adj)
    while todo:
        step={todo.pop()};seen=set(step)
        while step:
            v=step.pop()
            for n in adj[v]-seen:seen.add(n);step.add(n)
        todo-=seen
        comps.append((len(seen),sum(len(adj[v]) for v in seen)==2*len(seen)))
    return tuple(sorted(comps))

def pool(cat):
    lookup={(d,i):ts for d,i,w,ts in cat[0]}
    extra={};tokens={}
    for line in (p/'row_flags.txt').open():
        v=list(map(int,line.split()));d,i,w,n=v[:4]; rows=[];tt=[]
        for j in range(4,len(v),20):
            rows.append(v[j]);options=tuple(sorted(set(tuple(v[k:k+3]) for k in range(j+2,j+20,3))))
            tt.append(tokens.setdefault((d,v[j+1],options),len(tokens)))
        assert tuple(sorted(tt))==lookup[d,i]
        roles=Counter();ports=set()
        for j in range(n):
            g=pair_graph(rows,j);roles[g]+=1
            marked=tuple(sorted(t for t,r in zip(tt,rows) if r>>j&1))
            unmarked=tuple(sorted(t for t,r in zip(tt,rows) if not(r>>j&1)))
            ports.add((g,marked,unmarked))
        if n<17:roles[()]+=17-n;ports.add(((),(),tuple(sorted(tt))))
        extra[d,i]=(dict(roles),ports)
    return extra

def solve(cat,raw,case,cap,bank,rootids,sites,out):
    ns,U,physical,gr,available,rows=matrix(case,cap,cat,rootids,bank)
    costs={(d,i):(w,ts) for d,i,w,ts in physical}
    for g,i in sites:
        dest=out/f'd{g}_i{i}.json'
        if dest.exists():continue
        W,root=costs[g,i];counts=Counter(root);roles=raw[g,i][0]
        n_other=list(ns);n_other[g]-=1
        unions=set()
        for d,j,w,t in physical:
            if not n_other[d]:continue
            if U[d]-w+U[g]-W>sum(ns[k]*v for k,v in U.items())-11940:continue
            for role,anc,ext in raw[d,j][1]:
                if role in roles:unions.add((d,role,w,anc,ext))
        Ds={d for d,n in enumerate(n_other) if n};cols={d:z for z,d in enumerate(sorted(Ds))}
        RI={r:len(cols)+z for z,r in enumerate(sorted(roles))}
        ext_tokens={t for d,role,w,aa,bb in unions for t in bb}
        anc_tokens={t for d,role,w,aa,bb in unions for t in aa}
        missing=set(root)-available
        ordinary=[r for r in rows if all(t in ext_tokens for t in r)]
        through=set()
        for r in rows:
            for t in set(r)&set(counts):
                a=list(r);a.remove(t)
                if all(v in anc_tokens for v in a):through.add((t,tuple(a)))
        if missing or set(root)-{t for t,a in through}:
            dest.write_text(json.dumps({'empty_anchor':True})+'\n');continue
        ext={t:len(cols)+len(RI)+j for j,t in enumerate(sorted(ext_tokens))}
        anc={t:len(cols)+len(RI)+len(ext)+j for j,t in enumerate(sorted(anc_tokens))}
        floors={t:len(cols)+len(RI)+len(ext)+len(anc)+j for j,t in enumerate(sorted(counts))}
        n=len(cols)+len(RI)+len(ext)+len(anc)+len(floors)
        rr=[];cc=[];vv=[];rhs=[]
        def add(v,r):
            rr.extend([len(rhs)]*len(v));cc.extend(v);vv.extend(v.values());rhs.append(r)
        for d,role,w,aa,bb in unions:
            coeff=Counter(anc[t] for t in aa);coeff.update(ext[t] for t in bb)
            coeff[cols[d]]=-1;coeff[RI[role]]=-1;add(coeff,-w)
        for r in ordinary:add({ext[t]:-n for t,n in Counter(r).items()},0)
        for t,aa in through:
            coeff={anc[j]:-k for j,k in Counter(aa).items()};coeff[floors[t]]=1;add(coeff,0)
        obj={cols[d]:n_other[d] for d in Ds};obj.update({RI[r]:k for r,k in roles.items()});obj.update({floors[t]:-k for t,k in counts.items()})
        add(obj,11940-W-.15)
        A=coo_matrix((vv,(rr,cc)),shape=(len(rhs),n)).tocsr()
        sol=linprog(np.zeros(n),A_ub=A,b_ub=rhs,bounds=[(-10000,10000)]*n,method='highs')
        result={'case':case,'weight_cap':cap,'center_degree':g,'center_index':i,'anchor_weight':W,'port_columns':len(unions),'ordinary_rows':len(ordinary),'anchor_rows':len(through),'open':True}
        if sol.success:
            allrows=55-g
            for scale in (1000,100000,10000000):
                e={t:round(scale*sol.x[j]) for t,j in ext.items()}
                a={t:round(scale*sol.x[j]) for t,j in anc.items()}
                b={r:round(scale*sol.x[j]) for r,j in RI.items()}
                minima={t:min(sum(a[j] for j in aa) for h,aa in through if h==t) for t in counts}
                floor=min(sum(e[j] for j in rr) for rr in ordinary)
                tops={d:max(scale*w-b[r]+sum(a[t] for t in aa)+sum(e[t] for t in bb) for du,r,w,aa,bb in unions if du==d) for d in Ds}
                upper=scale*W+sum(k*b[r] for r,k in roles.items())+sum(n_other[d]*tops[d] for d in Ds)-allrows*floor-sum(counts[t]*minima[t] for t in counts)
                if upper<scale*11940:
                    result.update(open=False,scale=scale,total=upper,exterior=e,interior=a,role_price=[[r,x] for r,x in b.items()],point_ceil=tops,outer_floor=floor,anchor_floor=minima);break
        tmp=dest.with_suffix('.tmp');tmp.write_text(json.dumps(result,separators=(',',':'))+'\n');tmp.replace(dest)
        print(case,cap,g,i,len(unions),len(ordinary),len(through),result['open'],result.get('total'),flush=True)
if __name__=='__main__':
    case=int(sys.argv[1]);cap=int(sys.argv[2]);center=int(sys.argv[3])
    cat=parse();raw=pool(cat)
    f=p/'floor545'/f'case{case}_w{cap}.txt';bank={tuple(map(int,x.split())) for x in f.read_text().splitlines()}
    rootids=set(map(int,(p/'floor545'/f'roots_{case}.txt').read_text().split()))
    sites=sorted(s for s in bank if s[0]==center)
    if len(sys.argv)>4:sites=[s for s in sites if s[1] in set(map(int,sys.argv[4:]))]
    out=p/f'anchor_{case}_{cap}_{center}';out.mkdir(exist_ok=True)
    print('marked target',case,cap,sites,flush=True)
    solve(cat,raw,case,cap,bank,rootids,sites,out)
