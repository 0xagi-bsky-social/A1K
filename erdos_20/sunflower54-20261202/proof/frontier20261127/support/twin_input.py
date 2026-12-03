"""Price complete physical links and record the positions of marked private twins."""
from pathlib import Path
import json,sys
from collections import Counter,defaultdict

here=Path(__file__).resolve().parent
prior=here.parents[1]/'frontier20261120_push'/'next'
sys.path.insert(0,str(prior))
from catalogue import physical
from marked_pair import flag

def main():
    scale,terms,upper=json.loads((here/'bound_55_20_17_low7.json').read_text())
    y=dict(terms);T=[tuple(map(int,l.split())) for l in (prior/'tokens.txt').open()]
    ids={t:i for i,t in enumerate(T)}
    order=sorted(range(len(T)),key=lambda i:(T[i][0]>7,i));tc={}
    for j,t in enumerate(order,1):tc[t]=y.get(0,0)+(1 if T[t][0]<=7 else -1)*y.get(j,0)
    assert not any(y.get(len(order)+k,0) for k in range(1,7))
    centers=[];ct=0
    pick=json.loads((here/'twin_corner_choices.json').read_text())
    used={(code,left,right) for x,z,w,_,ab,ac,bc in pick for code,left,right in [(x,ab,ac),(z,ab,bc),(w,ac,bc)]}
    with (here/'outside_input.txt').open('w') as out:
        for d in range(2,21):
            for i,link in enumerate(physical(d)):
                n=max(link).bit_length();freq=Counter(1<<j for t in link for j in range(n) if t&(1<<j))
                ts=[];bs=[]
                for r in link:
                    hits=Counter(r&t for t in link if t!=r)
                    sig=tuple(sorted(4*hits[r^v]+hits[v] for v in freq if r&v))
                    ts.append(ids[d,*sig]);bs.append(3*(d+hits[0])-sum(x//4 for x in sig))
                loss=max(0,sum(tc[t] for t in ts)-scale)
                if loss>upper-28*scale:continue
                print(d,n,sum(bs),loss,*link,*bs,file=out);ct+=1
                if 13<=d<=16:
                    twins=defaultdict(list)
                    for j,r in enumerate(link):
                        for v,c in freq.items():
                            if c==1 and v&r:twins[r^v].append(j)
                    for base,js in twins.items():
                        if len(js)!=2:continue
                        u=base&-base;v=base^u
                        for a,b in [(u,v),(v,u)]:
                            code=ts[js[0]]
                            if (code,freq[a],freq[b]) not in used:continue
                            # At each external point record counts of singleton and two pair cells.
                            marks=[]
                            for bit in freq:
                                if bit&(base|link[js[0]]|link[js[1]]):continue
                                m=[0]*3
                                for r in link:
                                    if r&bit:m[int(bool(r&a))+2*int(bool(r&b))]+=1
                                fp=flag([r^bit for r in link if r&bit],a,b)
                                marks.append([*m,fp])
                            centers.append([code,freq[a],freq[b],d,i,loss,sum(bs),sorted(marks)])
    (here/'twin_centers_flags.json').write_text(json.dumps(centers,separators=(',',':'))+'\n')
    flags=sorted({r[3] for center in centers for r in center[-1]})
    (here/'allowed_twin_flags.txt').write_text('0\n'+'\n'.join(map(str,flags))+'\n')
    print('allowed physical outside links',ct,'ordered marked centers',len(centers))

if __name__=='__main__':main()
