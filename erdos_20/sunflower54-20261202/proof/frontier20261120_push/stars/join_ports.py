"""Global necessary incidence balance of actual labeled rows and complete point links."""
from pathlib import Path
import sys,json
from collections import Counter
from array import array
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix
here=Path(__file__).resolve().parent
def main(v,profile,tag,cap_degree=16,overlap_bound=None,keep_stars=False,method=None,seconds=75,limit14=None,retain_models=None,require16=False,floor_override=None,forbidden_signatures=None,capture=False,rows_file=None,dis_cap=None):
    tokens=np.loadtxt(here/f'tokens_{v}.txt',dtype=np.int32)
    links=[list(map(int,l.split())) for l in (here/f'stars_{v}.txt').read_text().splitlines()]
    rows=np.fromfile(rows_file or here/f'rows_{v}.bin',dtype='<u2').reshape(-1,4)
    strengthened=tag.startswith('P14_') or overlap_bound is not None
    if strengthened:
        links=[l for l in links if l[0]!=16 or l[2]]
        deg=tokens[rows,0]
        corner=tokens[rows,1:]
        num_h=(corner//4).sum(axis=(1,2));num_e=(corner%4).sum(axis=(1,2))
        valid=(deg==16).sum(axis=1)<=1
        rows=rows[valid & (1+num_h//3+num_e//2<=(14 if overlap_bound is None else overlap_bound))]
        if overlap_bound is not None:
            exterior=(tokens[:,1:]//4+tokens[:,1:]%4).sum(axis=1)
            links=[l for l in links if l[0]<15 or min(exterior[z] for z in l[3:])<=l[0]-9]
    max_dis=dis_cap if dis_cap is not None else 19 if tag.startswith('no20') else 20
    if max_dis<20:
        ds=tokens[rows,0].sum(axis=1);cs=tokens[rows,1:]
        hh=(cs//4).sum(axis=(1,2));ee=(cs%4).sum(axis=(1,2))
        rows=rows[60+2*(hh//3)+ee//2-ds<=max_dis]
    if retain_models:
        names={tuple(int(v) for v in t):k for k,t in enumerate(tokens)}
        keep={}
        for degree,chosen in retain_models.items():
            keep[degree]=set()
            all_models=(here/f'eligible_{degree}.txt').read_text().splitlines()
            for idx in chosen:
                f=list(map(int,all_models[idx].split()));ids=[]
                if max(f).bit_length()>v-1:continue
                for r in f:
                    c=Counter(r&t for t in f if t!=r)
                    sig=(degree,*sorted(4*c[r^(1<<j)]+c[1<<j] for j in range(v-1) if r>>j&1))
                    ids.append(names[sig])
                keep[degree].add(tuple(sorted(ids)))
        links=[l for l in links if l[0] not in keep or tuple(l[3:]) in keep[l[0]]]
    if limit14 is not None:links=[l for l in links if l[0]!=14 or l[1]<=limit14]
    if cap_degree<16:
        links=[l for l in links if l[0]<=cap_degree]
        rows=rows[np.all(tokens[rows,0]<=cap_degree,axis=1)]
    if profile:
        mult=Counter(profile)
        links=[l for l in links if l[0] in mult]
        okay=np.ones(len(rows),dtype=bool)
        for d in range(6,17):okay&=(tokens[rows,0]==d).sum(axis=1)<=mult[d]
        rows=rows[okay]
    if forbidden_signatures:
        token_ids={tuple(map(int,t)):i for i,t in enumerate(tokens)}
        blocked={tuple(sorted(token_ids[t] for t in sig)) for sig in forbidden_signatures}
        rows=rows[np.fromiter((tuple(sorted(map(int,r))) not in blocked for r in rows),dtype=bool,count=len(rows))]
    while rows.size and not keep_stars:
        supported=set(map(int,np.unique(rows)))
        links=[l for l in links if all(t in supported for t in l[3:])]
        bylink=np.zeros(len(tokens),dtype=bool)
        for l in links:bylink[l[3:]]=True
        filtered=rows[np.all(bylink[rows],axis=1)]
        if len(rows)==len(filtered):break
        rows=filtered
    print('after matching',tag,len(links),len(rows),flush=True)
    n=len(tokens);ids=array('i');wts=array('i');ptr=array('i',[0])
    def col(items):
        for i,w in items:
            if w:ids.append(i);wts.append(w)
        ptr.append(len(ids))
    # Budget rows after the equality block are converted to standard <= inequalities.
    if profile:
        degrees=sorted(mult);degreeids={d:n+j for j,d in enumerate(degrees)}
        rownum=n+len(degrees)
    else:rownum=n+1
    special=rownum+1;disjoint=rownum+2;overlap=rownum+3
    floor=({16:440,17:467,18:505,19:552} if tag.endswith('plus') else {16:435,17:461,18:496,19:552})[v]
    if strengthened:floor={16:440,17:467,18:516}[v]
    if overlap_bound is not None and v==16:floor=442
    if floor_override is not None:floor=floor_override
    for d,W,ex,*ts in links:
        counts=Counter(ts)
        col([*counts.items(),(degreeids[d] if profile else n,1),(special,ex)])
    loc_h=(tokens[:,1:]//4).sum(axis=1);loc_e=(tokens[:,1:]%4).sum(axis=1)
    transT=loc_h[rows].sum(axis=1);transE=loc_e[rows].sum(axis=1)
    assert np.all(transT%3==0) and np.all(transE%2==0)
    T=transT//3;E=transE//2
    D=60+2*T+E-tokens[rows,0].sum(axis=1)
    assert all((13<=d<=20) for d in D)
    for r,dis,t in zip(rows,D,T):
        cnt=Counter(map(int,r))
        col([*((i,-z) for i,z in cnt.items()),(rownum,1),(disjoint,-dis),(overlap,-t)])
    zcol=[(degreeids[d],-mult[d]) for d in degrees] if profile else [(n,-v)]
    col(zcol+[(rownum,-57),(special,-1),(disjoint,2*floor),(overlap,72)])
    A=csc_matrix((wts,ids,ptr),shape=(overlap+1,len(ptr)-1));eq=A[:special+int(require16)].tocsr();ineq=A[special+int(require16):].tocsr()
    obj=np.zeros(A.shape[1]);obj[-1]=-1
    hi=np.concatenate((np.full(len(links),v),np.full(len(rows),57),[1]))
    sol=linprog(obj,A_eq=eq,b_eq=np.zeros(eq.shape[0]),A_ub=ineq,b_ub=np.zeros(ineq.shape[0]),bounds=np.c_[np.zeros(len(hi)),hi],method=method or ('highs-ipm' if not profile else 'highs'),options={'time_limit':seconds})
    record=dict(v=v,cap_degree=cap_degree,max_dis=max_dis,floor=floor,profile=profile,stars=len(links),rows=len(rows),status=sol.message)
    if sol.success:
        # With A_eq x=0, any signed integer equality prices may be used.
        for scale in (10**7,10**9,10**11):
            y=[round(-x*scale) for x in sol.eqlin.marginals]+[max(0,round(-x*scale)) for x in sol.ineqlin.marginals]
            # All accumulated products fit in Python integers.
            cost=0
            for j,(l,h) in enumerate(zip(ptr,ptr[1:])):
                rem=int(j==len(hi)-1)*scale-sum(y[ids[k]]*wts[k] for k in range(l,h))
                cost+=max(0,rem)*int(hi[j])
            if cost<scale or sol.x[-1]>.99:break
        record.update(scale=scale,dual=y,upper=cost//scale,value=float(sol.x[-1]))
        if capture and sol.x[-1]>.99:
            record['positive_rows']=[[list(map(int,rows[j])),float(sol.x[len(links)+j])] for j in np.flatnonzero(sol.x[len(links):len(links)+len(rows)]>1e-8)]
        print('exact scale upper',cost//scale,'solver',sol.x[-1],flush=True)
    (here/f'join_{tag}.json').write_text(json.dumps(record,separators=(',',':'))+'\n')
if __name__=='__main__':
    v=int(sys.argv[1]);tag=sys.argv[2];main(v,list(map(int,sys.argv[3:])),tag,14 if 'cap14' in tag else 16)
