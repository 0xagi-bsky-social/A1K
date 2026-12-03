"""Bounds on the number of exact three-site overlaps at order 55 from both local pair counts and local weight."""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb
from pathlib import Path
from argparse import ArgumentParser
import numpy as np
from caro55 import histograms

here=Path(__file__).resolve().parent
source=here.parents[1]/'frontier20261120_push/next/all_links.txt'
def main():
    parser=ArgumentParser()
    parser.add_argument('--edge-cap',type=int,default=544)
    cap=parser.parse_args().edge_cap
    weight_floor=6*55*56-12*cap
    prefix='triple_graph55' if cap==544 else f'triple_graph55_e{cap}'
    tab=defaultdict(set)
    for l in source.open():
        d,*K=map(int,l.split())
        if not 6<=d<=16:continue
        union=0
        for e in K:union|=e
        span=union.bit_count()
        if span>=18:continue
        counts=Counter()
        for e in K:
            bits=[j for j in range(e.bit_length()) if e>>j&1]
            counts.update(combinations(bits,2))
        b=sum(comb(q,2) for q in counts.values())
        m=sum(not(e&f) for e,f in combinations(K,2))
        assert b==sum((e&f).bit_count()==2 for e,f in combinations(K,2))
        weight=3*d*d+6*m-2*b
        for s in range(max(span+1,17),19):
            tab[s,d].add((b,weight))
    scale=1024
    nums=np.array([*range(0,41),*range(42,101,2),*range(104,257,4)],dtype='int64')
    for s,m in ((17,14),(18,14),(17,15),(18,15),(18,16)):
        domain=[]
        for d in range(6,m+1):
            a=np.asarray(sorted(tab[s,d]),dtype='int64')
            domain.append((scale*a[:,0:1]-nums*a[:,1:2]).min(axis=0))
        G=np.stack(domain)
        print('board',s,'max',m,'min b by local degree',*(G[:,0]//scale),flush=True)
        H=np.asarray(list(histograms(s,m)),dtype='int64')
        if m==14:
            H=H[(H[:,0:3].sum(1)==0)&(H[:,-1]>=2)]
            H=H[(H[:,3]==0)|(H[:,-1]>=4)]
            if s==18:H=H[(H[:,-1]<=9)&(H[:,3]<=5)]
        d=np.arange(6,m+1)
        fixed_lb=(4*55*56+4*(220-10*s)+H@(d%2)-3*H@(d*d)+7)//8
        tmin=[];emin=[];attain=[]
        for idx in range(0,len(H),2000):
            h=H[idx:idx+2000]
            # 3T ≥ Σ(b_x−λw_x)+λ W0.
            bounds=h@G+weight_floor*nums
            where=bounds.argmax(1)
            t=(bounds.max(1)+3*scale-1)//(3*scale)
            e=(4*55*56+4*t+h@(d%2)-3*h@(d*d)+7)//8
            tmin.extend(t);emin.extend(e);attain.extend(where)
        tmin=np.asarray(tmin);emin=np.asarray(emin)
        with (here/f'{prefix}_{s}_{m}.txt').open('w') as out:
            for h,t,e,p in zip(H,tmin,emin,attain):
                print(*h,'|',t,e,nums[p],file=out)
        print('retained base spectra',len(H),'minimum overlaps',int(tmin.min()),
              'minimum E',int(emin.min()),'maximum E-floor',int(emin.max()),
              f'impossible E>{cap}',int((emin>cap).sum()),
              'improved floors over scalar tangency',int((emin>fixed_lb).sum()),flush=True)
if __name__=='__main__':main()
