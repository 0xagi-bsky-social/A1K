from itertools import combinations_with_replacement
from collections import defaultdict,Counter
import json,sys
from coverage import here,q
sys.path.insert(0,str(q/'low4'));import reciprocal_small as rs
opens=(11,17,19,20,21,23,24,31,32,33,34,35)
def graph(K,v):
    rows=[t^v for t in K if t&v]
    if not rows:return 0
    if len(rows)==1:return 1
    if len(rows)==2 and not rows[0]&rows[1]:return 2
    return -1
def weight(K):
    n=len(K);return 3*n*n+sum(6*int(not a&b)-2*((a&b).bit_count()==2)for j,a in enumerate(K)for b in K[:j])
def main():
    states=json.loads((here/'degree6_assignments.json').read_text());idx=Counter();roles=defaultdict(list);maximum=defaultdict(int)
    for l in (rs.old/'all_links.txt').open():
        d,*K=map(int,l.split());i=idx[d];idx[d]+=1
        if d>16 or max(K).bit_length()>17 or (d==16 and i not in opens):continue
        if d==6:
            if i!=231:continue
            six=K
        w=weight(K);maximum[d]=max(maximum[d],w)
        if d<14:continue
        marked=list(rs.marked(K))
        for v in range(max(K).bit_length()):
            x=1<<v;g=graph(K,x)
            if g<=0:continue
            port=tuple(sorted((t,b[x]) for t,b in marked if x in b))
            roles[d,g,port].append((w,sum(rs.W[t] for t,_ in port),i,v))
    W=weight(six);sumw=defaultdict(lambda:-10**9);survivors=[]
    for j,(e,values) in enumerate(states):
        assert e==231;o=[roles[d,graph(six,v),tuple(tuple(t) for t in ports)] for v,d,ports in values]
        if not all(o):continue
        if W+sum(g[0][1] for g in o)<6*222:continue
        d0=[6,*[d for v,d,ps in values]];scope=220-sum(d0);pAt=next(i for i,r in enumerate(values) if r[1]==16)
        for rem in combinations_with_replacement(range(6,11),5):
            if sum(rem)!=scope:continue
            H=tuple(sorted((*d0,*rem)));other=sum(maximum[d] for d in rem)+W+sum(max(z[0] for z in c) for i,c in enumerate(o) if i!=pAt)
            for p,_,i,v in o[pAt]:
                cap=other+p;sumw[H]=max(sumw[H],cap)
                if cap>=12216:survivors.append((j,list(H),i,v,cap))
    print('spectra maximal weights',sorted(sumw.items()),'surviving rooted colorings',len(survivors),'by sixteen root',sorted(Counter(x[2] for x in survivors).items()),flush=True)
    (here/'six19_survivors.json').write_text(json.dumps(survivors,separators=(',',':'))+'\n')
if __name__=='__main__':main()
