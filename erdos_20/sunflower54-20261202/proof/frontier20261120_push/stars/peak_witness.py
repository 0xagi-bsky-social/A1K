"""Extend a separating price to all stars and identify row types required by any solution."""
from array import array
from collections import Counter,defaultdict
from itertools import permutations,product
from pathlib import Path
import json,struct
H=Path(__file__).resolve().parent

def getu(v,price,override=None,pointed=False):
    data=json.loads((H/f'join_{price}.json').read_text())
    tok=[tuple(map(int,line.split())) for line in (H/f'tokens_{v}.txt').read_text().splitlines()]
    links=[list(map(int,line.split())) for line in (H/f'stars_{v}.txt').read_text().splitlines()]
    dy=data['dual'] if override is None else override
    pr=dy[:len(tok)];A,B,C=dy[-3:];assert min(A,B,C)>=0
    low=data['floor'];UB=A-2*low*B-72*C
    scores={};at_token={}
    for d,W,s,*ts in links:
        if d>data.get('cap_degree',16):continue
        if d==16 and not s:continue
        if d>=15 and all(sum(a//4+a%4 for a in tok[t][1:])>d-9 for t in ts):continue
        z=sum(pr[t] for t in ts)+s*A
        scores[d]=min(scores.get(d,z),z)
        for t in ts:at_token[t]=min(at_token.get(t,z),z)
    layer={(0,0):0}
    for step in range(1,v+1):
        nxt={}
        for (a,b),z in layer.items():
            for d,val in scores.items():
                k=(a+d,b+(d==16))
                if k[0]<=228 and k[1]<=1:nxt[k]=min(z+val,nxt.get(k,z+val))
        layer=nxt
        if step==v-4:rest=layer.copy()
    sm=min(z for (t,b),z in layer.items() if t==228)
    allowed=set();kept=Counter();allrows=0
    for r in struct.iter_unpack('<HHHH',(H/data.get('rows_file',f'rows_{v}.bin')).read_bytes()):
        ts=[tok[t] for t in r];deg=[t[0] for t in ts]
        if deg.count(16)>1 or max(deg)>data.get('cap_degree',16):continue
        h=sum(a//4 for t in ts for a in t[1:])//3;e=sum(a%4 for t in ts for a in t[1:])//2
        p=1+h+e
        if p>13:continue
        dis=60+2*h+e-sum(deg)
        if dis>data.get('max_dis',20):continue
        val=-sum(pr[t] for t in r)-dis*B-h*C
        allrows+=1
        lower=sm
        if pointed:
            if not all(t in at_token for t in r):continue
            tail=[rest[k] for a in range(2-deg.count(16)) if (k:=(228-sum(deg),a)) in rest]
            if not tail:continue
            lower=sum(at_token[t] for t in r)+min(tail)
        if lower+57*val<=UB:
            allowed.add(tuple(sorted(ts)));kept[p]+=1
    print('all stars price',sm,'UB',UB,'full domain',allrows,'eligible',dict(sorted(kept.items())),flush=True)
    return allowed
if __name__=='__main__':getu(16,'minpeak16_12')
