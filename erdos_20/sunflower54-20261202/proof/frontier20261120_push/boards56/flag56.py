"""Second-order trace and physical point-link marginals at a single large site."""
from fullstars56 import *
from flag_facets import facets
from flag_pairs import add_blocks
from flag_sides import build_marks,join_blocks
from math import comb
from sector56 import marks
def build(d,N,binary,fbin,j=0,board=-1,mask=0,interior=(),zero=(),pairblocks=False,sideblocks=False,freeMixed=False,ext8=False):
    mark=marks(board,mask) if board>=0 else None
    (n,base,blocks),meta=initial(d,N,binary,join=bool(j),marked=mark,interior=interior,zero_sides=zero,secondnine='unique',freeMixed=freeMixed)
    root=tuple(F)+tuple(r<<6 for r in (F if d==20 else F[1:]));E=N-d;all_marks=set(mark or ())|set(interior);side_masks={63<<(6*j) for j in zero};G=[g for g in all_automorphisms(root) if (not all_marks or {im(t,g) for t in all_marks}==all_marks) and (not side_masks or {im(t,g) for t in side_masks}==side_masks)]
    assert len(G)==meta['group']
    space=[bit(z) for k in range(5) for z in combinations(range(12),k)]
    pending=set(space);baseof={};toref={};stabs={}
    while pending:
        r=min(pending);orb={}
        for g in G:
            t=im(r,g)
            if t not in orb:
                inv=[0]*12
                for i,v in enumerate(g):inv[v]=i
                orb[t]=inv
        stabs[r]=[g for g in G if im(r,g)==r];pending.difference_update(orb)
        for t,g in orb.items():baseof[t]=r;toref[t]=g
    reps=sorted(stabs);ix={t:reps.index(k) for t,k in baseof.items()};assert len(reps)==meta['trace_orbits']
    units={t:(20,17,6,2,1)[t.bit_count()] for t in space}
    Y=[t for t in space if t and sum(not t&r for r in root)<19 and not(d==20 and board>=0 and (t&63).bit_count()==2 and (t>>6).bit_count()==2 and t not in mark) and not any(t.bit_count()==4 and (t&s)==t for s in side_masks)]
    # Replace the broad original [0,1] scaling by sharper capacities only for pair variables.
    cap={}
    for t in Y:
        k=t.bit_count();used=sum(t&r==t for r in root)
        capacity=min((16,6,2,1)[k-1]-used,20-d+sum(not r&t for r in root))
        if used and k<4:capacity=min(capacity,(8,3,1)[k-1])
        cap[t]=capacity
    Y=[t for t in Y if cap[t]>0];relevant=[x for x in reps if x in Y];inY=set(Y);canon={}
    for r in relevant:
        todo=set(Y);m={}
        while todo:
            u=min(todo);o={im(u,g) for g in stabs[r]};assert o<=todo;todo-=o
            m.update((t,u) for t in o)
        canon[r]=m
    vars={};fw={};sc={};profiles={}
    def pairkey(r,c):return r,canon[r][c]
    raw=[]
    for r in relevant:
        for c in sorted(set(canon[r].values())):
            main=(r,c);rev=pairkey(baseof[c],im(r,toref[c]));identity=min(main,rev)
            if not freeMixed and N==56 and d==20 and all((t&63).bit_count()==2 and (t>>6).bit_count()==2 for t in (r,c)):continue
            if N==56 and ((r&63==r and c&4032==c) or (r&4032==r and c&63==c)) and r.bit_count()==c.bit_count()==4:continue
            for h in range(min(4-r.bit_count(),4-c.bit_count())+1):
                ell=(r&c).bit_count()+h
                if ell>=4:continue
                if h==0 and any((r&f)==(c&f)==(r&c) for f in root):continue
                U=cap[r]*cap[c]-(cap[r] if c==r else 0)
                if not U:continue
                key=(*identity,h)
                if key not in vars:vars[key]=n;n+=1;sc[vars[key]]=U
                idx=vars[key];assert sc[idx]==U;fw[r,c,h]=idx
    for r in relevant:
        seen={}
        for u in Y:
            c=canon[r][u];z=[]
            for h in range(min(4-r.bit_count(),4-u.bit_count())+1):
                idx=fw.get((r,c,h))
                if idx is not None:z.append((h,idx,sc[idx]))
            seen[u]=z
        profiles[r]=seen
    red=dict(base)
    def cut(row,rhs):
        key=tuple(sorted((i,w) for i,w in row.items() if w));red[key]=min(red.get(key,rhs),rhs)
    def add(z,i,w):
        if w:z[i]+=w
    def equality(z,rhs=0):cut(z,rhs);cut({a:-v for a,v in z.items()},-rhs)
    if not freeMixed and N==56 and d==20:
        mixed=Counter()
        for t in Y:
            if (t&63).bit_count()==2 and (t>>6).bit_count()==2:mixed[ix[t]]+=units[t]
        cut(mixed,1)
    # p-free third-party volumes about an individual row.
    for r in relevant:
        orig=ix[r];c0=units[r];k=4-r.bit_count();sliceCount=defaultdict(Counter);through=defaultdict(Counter);allrow=Counter()
        for u,opts in profiles[r].items():
            s=r&u;rangeU=Counter()
            for h,idx,w in opts:
                rangeU[idx]+=w;allrow[idx]+=w;sliceCount[s,h][idx]+=w
                a=s
                while True:
                    for j0 in range(min(3-a.bit_count(),h)+1):
                        if a or j0:through[a,j0][idx]+=comb(h,j0)*w
                    if not a:break
                    a=(a-1)&s
            if u==canon[r][u] and rangeU:
                rangeU[orig]-=c0*(cap[u]-(u==r));cut(rangeU,0)
        allrow[orig]-=c0*(E-1);equality(allrow)
        for (s,h),row in sliceCount.items():
            m=s.bit_count()+h;used=sum((f&r)==s for f in root) if h==0 else 0
            upper=(18 if m==0 and used>=13 else (20,7 if ext8 and h==1 and not s else 8,3,1)[m])*comb(k,h)-used
            row[orig]-=upper*c0;cut(row,0)
        for (s,h),row in through.items():
            m=s.bit_count()+h;known=sum((f&s)==s for f in root) if h==0 else 0
            upper=(((14 if ext8 and h==1 and not s else 16),6,2)[m-1]-1)*comb(k,h)-known
            row[orig]-=upper*c0;cut(row,0)
    # Anonymous external point links contribute measured pair-overlap costs.
    costs=[Counter() for a in range(4)];orbs=Counter(baseof[t] for t in Y)
    for r in relevant:
        sz=orbs[r];costs[3][ix[r]]+=(4-r.bit_count())*sz*units[r]
        for u,opts in profiles[r].items():
            for h,idx,w in opts:
                if h:costs[(u&r).bit_count()+h-1][idx]+=h*w*sz
    for co in facets(ext8):
        z=Counter()
        for v,expr in zip(co,costs):
            for idy,w in expr.items():z[idy]+=v*w
        cut(z,0)
    # The three absolute pair-overlap counts include every ordered pair of
    # exterior rows at a named site, conditioned on the first row's near trace.
    point_todo=set(range(12));sizes=[];flags={};sites={}
    while point_todo:
        a=min(point_todo);point_todo-={g[a] for g in G};a_bit=1<<a;pointrows=[t for t in Y if t&a_bit];stab=[g for g in G if g[a]==a]
        pstar=tuple(sorted(r^a_bit for r in root if r&a_bit));shape,labs=canonical_graph(pstar);kn=bit(labs);traces={t&kn for t in pointrows}|{bit(z) for k in range(4) for z in combinations(labs,k)};key={t:min(im(t,g) for g in stab) for t in traces}
        by=defaultdict(Counter)
        for t in pointrows:
            tr=t&kn;by[key[tr],0][ix[t]]+=units[t];r=baseof[t];invg=toref[t]
            for u in pointrows:
                gimage=im(u,invg);cat=canon[r][gimage]
                for h in range(min(4-t.bit_count(),4-u.bit_count())+1):
                    idx=fw.get((r,cat,h))
                    if idx is not None:by[key[tr],(t&u).bit_count()+h][idx]+=sc[idx]
        pats=set();rel={i:bit(labs[j] for j in range(5) if i>>j&1) for i in range(32)}
        flags[a]={}
        if sideblocks:
            sig,signature=build_marks(root,a,stab,labs,im)
            for g in G:
                if g[a] not in sites:
                    inverse=tuple(g.index(i) for i in range(12));sites[g[a]]=a,inverse,sig
        for p in projections(shape,fbin,2):
            scores=Counter()
            for off in range(0,len(p),4):
                s=key[rel[p[off]]];scores[s,0]+=1
                for k0 in range(1,4):
                    if p[off+k0]:scores[s,k0]+=p[off+k0]
            if sideblocks:
                sign=signature(tuple(p))
                if sign not in flags[a]:flags[a][sign]=n;n+=1
                k=(-1,sign);scores[k]=1;by[k][flags[a][sign]]=1
            pats.add(tuple(sorted(scores.items())))
        labels=sorted(set(by)|{k for pat in pats for k,w in pat});idx={k:i for i,k in enumerate(labels)};blocks.append(([tuple(sorted(by[s].items())) for s in labels],sorted(tuple((idx[k],w) for k,w in pat) for pat in pats)));sizes.append((len(by),len(pats)))
    if sideblocks:join_blocks(blocks,G,root,sites,Y,ix,units,im,flags,side_masks,all_marks)
    pb=add_blocks(blocks,G,Y,root,cap,units,ix,baseof,toref,canon,fw,sc,im,E) if pairblocks else []
    return (n,sorted(red.items()),blocks),dict(initial=meta,pair_variables=len(vars),constraints=len(red),star_projection_blocks=sizes,pairblocks=pb)
def run(d,N,bin,fb,mode,j,board,mask,pairblocks=False,zero=(),sideblocks=False,freeMixed=False,ext8=False):
    m,meta=build(d,N,bin,fb,j,board,mask,pairblocks=pairblocks,zero=zero,sideblocks=sideblocks,freeMixed=freeMixed,ext8=ext8);tag=('pairs' if pairblocks else 'flag')+('z'+''.join(map(str,zero)) if zero else '')+('side' if sideblocks else '')+('nomixbound' if freeMixed else '')+('e8' if ext8 else '');fn=H/f'{tag}-{N}-{d}-j{j}-b{board}-m{mask}.json';old=json.loads(fn.read_text()) if mode=='check' else None;print('FLAGS MODEL',d,N,meta,flush=True);cert=old['cert'] if old else discover(m);margin=exact(m,cert) if cert is not None else None;doc=json.loads(json.dumps(dict(d=d,N=N,board=board,mask=mask,meta=meta,cert=cert,margin=margin)))
    if mode=='check':assert doc==old
    else:fn.write_text(json.dumps(doc,separators=(',',':'))+'\n')
    print('FLAGS',d,N,j,board,mask,margin,flush=True)
if __name__=='__main__':
    bin,fb,mode,N,d,j,board,mask,*extra=sys.argv[1:];run(int(d),int(N),bin,fb,mode,int(j),int(board),int(mask),'pairs' in extra,tuple(map(int,next((s[1:] for s in extra if s.startswith('z')),''))),'side' in extra,'nomixbound' in extra,'e8' in extra)
