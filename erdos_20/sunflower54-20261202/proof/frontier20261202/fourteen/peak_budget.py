"""All physical maximum stars with a bounded common degree of their peak points."""
from itertools import combinations
from collections import Counter
from pathlib import Path
p=Path(__file__).resolve().parent
source=p.parents[1]/'frontier20261120_push/next/all_links.txt'
stars=[list(map(int,l.split()[1:]))for l in source.open()if l.split()[0]=='14']
assert len(stars)==200
def inspect(h,c):
    q=(14*h)//55
    f=lambda k:(k-q)*(k-q-1)//2
    slack=c*h*(h-1)//2-q*14*h+55*q*(q+1)//2
    records=[];dist=Counter();mins=Counter()
    for i,K in enumerate(stars):
        deg=[sum(r>>j&1 for r in K)for j in range(16)]
        opt=[]
        for S in combinations([j for j,v in enumerate(deg)if v<=c],h-1):
            mask=sum(1<<j for j in S);holes=sum(c-deg[j]for j in S)
            counts=Counter(1+(r&mask).bit_count()for r in K)
            penalty=sum(f(k)*v for k,v in counts.items())
            cost=holes+penalty
            if cost<=slack:
                rec=(i,mask,holes,*[counts[k]for k in range(1,5)])
                records.append(rec);dist[holes,penalty]+=1
            opt.append(cost)
        mins[min(opt,default=1000)]+=1
    print('peaks',h,'codegree',c,'budget',slack,'viable',len({r[0]for r in records}),'marked',len(records),'root minima',sorted(mins.items()),'costs',sorted(dist.items()),flush=True)
    if h==5 and c==2:
        (p/'h5c2_marks.txt').write_text(''.join(' '.join(map(str,line))+'\n' for line in records))
    return records
if __name__=='__main__':
    for h in range(5,14):
        c=2
        if 55*((14*h)//55)*(((14*h)//55)-1)//2+((14*h)%55)*((14*h)//55)>c*h*(h-1)//2:
            print('peaks',h,'codegree 2 excluded by integer convexity');continue
        rows=inspect(h,c)
        if h==6:assert not rows
