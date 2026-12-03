"""Validate labeled chart coverage and every residual rational certificate in the marked P3 domain."""
from extract import H,MAIN,BASE,T,pairs,records,stem
from pathlib import Path
from collections import Counter
from itertools import combinations
from functools import cache
import sys,json,time
sys.path.insert(0,str(MAIN))
from adjacent_domains import install as split
import independent as ind
from domains import autos,physical
from supports import shape
import efficient_prices as ep
sys.path.insert(0,str(MAIN/'long_marks'))
from prepare import install as install_long
def replay():
    split();install_long()
    summary=Counter()
    datafile=H/'certificate_index.jsonl'
    with datafile.open('w') as index:
        for a,b in pairs():
            d=H/f'pair_{a}_{b}';org=stem(a,b);cases=records(a,b);roles={int(z[0]):z for l in (org/f'mobile_roles_{a}.txt').read_text().splitlines() for z in [l.split()]}
            log=d/'checked.log'
            while not log.exists() or len(log.read_text().splitlines())!=len(cases):time.sleep(1)
            checks={z[0]:{z[i]:int(z[i+1]) for i in range(1,len(z),2)} for l in log.read_text().splitlines() for z in [l.split()]}
            cache={};ct=Counter()
            for tag,far,na,nb,g,src in cases:
                na=int(na);nb=int(nb);root,role=map(int,tag.split('_'));_,_,near,vmark,_,_=roles[role]
                ff=tuple(sorted(physical(16)[a]));sites=ind.points(ff);group=autos(ff);ind.group_check(group,ff)
                comm=tuple(e^(1<<root) for e in ff if e>>root&1);w=ind.points(comm);free=sorted(set(sites)-set(w)-{root})
                mp={x:i for i,x in enumerate(w+free)};shared=tuple(sorted(ind.shift(e,mp) for e in comm));fixed=tuple(sorted(ind.shift(e,mp) for e in ff if not e>>root&1))
                gg=tuple(set(tuple(free.index(pi[x]) for x in free) for pi in group if pi[root]==root and all(pi[x]==x for x in w)))
                folder=d/tag
                assert ind.fileints(folder/'shared')==shared and ind.fileints(folder/'fixed')==fixed
                left=ind.near_shapes(near,int(vmark),shared);right=ind.fileints(H/f'orient_{far}.txt');assert ind.fileints(folder/'near')==left
                key=root,na,nb
                if key not in cache:cache[key]=ind.generic_weights(folder/'boards',len(w)+len(free),[gg],[range(len(free))],len(w),na-len(w),nb)
                boards=cache[key];row=checks[tag]
                assert row['boards']==len(boards) and row['layouts']==len(boards)*len(left)*len(right)
                raw=(folder/'results.log').read_text().splitlines()[-1].split();assert int(raw[13])==row.get('forced_intersecting',0) and int(raw[15])==row['initial_upper'] and int(raw[17])==row['open_reconstructed']==row['integer_covers']+row['rational_rows']
                cs=[tuple(map(int,l.split())) for l in (folder/'strong_hard.txt').read_text().splitlines()];assert len(cs)==row['rational_rows']
                for bi,ii,jj,old in cs:
                    n,X,Y=boards[bi];assert n<25
                    q=tuple(ind.faces(left[ii],X)+ind.faces(right[jj],Y));tr,bitmap,_=ind.by_n(n)
                    for e in q:bitmap&=ind.allowed(n,fixed,e)
                    assert not bitmap&1
                    R=[e|1<<25 for e in fixed]+[e|1<<26 for e in q]+[e|3<<25 for e in shared]
                    def cap(t,D):return 1 if t.bit_count()==4 else max(0,{1:D,2:6,3:2}[t.bit_count()]-sum(e&t==t for e in R))
                    good=sorted(tr[i] for i in ind.maskbits(bitmap));assert len(R)+sum(cap(t,20) for t in good)==old
                    cand=tuple(t for t in good if cap(t,16)>0);ub=tuple(cap(t,16) for t in cand);goal=55-len(R)
                    pool=ep.constraints(cand,ub,tuple(R),n);cost,den,zz,_=ep.fast17.cover(pool,ub,goal) or ep.fast17.tight.cert(cand,ub,pool,goal)
                    obj={'case':[a,b,tag,bi,ii,jj],'cost':cost,'den':den,'goal':goal};assert cost<den*goal
                    obj['prices']=zz;ind.verify_prices(R,cand,ub,obj,goal,degree=16,disjoint_witness=True)
                    print(json.dumps(obj,separators=(',',':')),file=index)
                ct.update({k:row[k] for k in ('boards','layouts','integer_covers','rational_rows','open_reconstructed')});ct['roles']+=1
            print(a,b,dict(ct),flush=True);summary.update(ct)
    print('all fifteen unordered physical pairs, exact marked roles and prices',dict(summary),flush=True)
if __name__=='__main__':replay()
