"""Reject a shared-row frame when conditioning its neighbors cannot meet the incidence sums."""
from collections import defaultdict
from functools import cache
import sys
import numpy as np
from row_consistency import here,trial,all_roots,weight,load_root
from reprice import RowPrice,lookup
from anchor_frames import swap_middle


class Stage:
    def __init__(self,i):
        self.i=i;self.K=all_roots()[i]
        self.rootW=sum(weight(self.K,r) for r in self.K)
        self.sites,rows,self.angles=trial(i,15,True);self.corners=[];self.const=0;self.extra=False
        self.a=np.array([1,0,1,1],dtype='int64');self.b=np.array([0,1,1,4],dtype='int64')
        self.scale=[1]*4
        if (here/f'mate_transport_{i}_c11_k4_holes.npz').exists():self.rp=RowPrice(i,4);self.extra=True
        elif (here/f'mate_transport_{i}_c11_k3_holes.npz').exists() or (here/f'outside_proof_{i}_c11_k3_0.npz').exists():
            self.rp=RowPrice(i);self.extra=True
        if self.extra:self.scale.append(self.rp.unit)
        self.h=len(self.scale);self.missing=-10**12
        self.degree=np.arange(16,dtype='int64')[None,:,None]
        self.prices=np.array([-96,-48,-12,0,12,24,40,56,72,84,96,112,128,156,208,288],dtype='int64')[None,None,None,:]*np.array(self.scale)[None,None,:,None]
        scoring=[];third=[[] for _ in self.sites]
        for e,angles in enumerate(self.angles):
            for v,x,y,c in angles:third[v].append((e,c))
        for v,group in enumerate(self.sites):
            incoming=group[:,2::3].sum(axis=1);g=group[:,0];w=group[:,1]
            vals=w[:,None]*self.a[None,:]+incoming[:,None]*self.b[None,:]
            if self.extra:
                p=self.rp;rw=p.unit*w-p.grade[v]*g
                for e,c in third[v]:rw-=lookup(*p.proj[e,v],group[:,c])
                vals=np.c_[vals,rw]
            scoring.append(vals)
        self.base=np.full((17,16,self.h),self.missing,dtype='int64')
        for v,group in enumerate(self.sites):np.maximum.at(self.base[v],group[:,0],scoring[v])
        self.maxg=np.zeros(16,dtype='int64');self.maxrow=np.zeros(16,dtype='int64')
        self.match={};self.sequence=defaultdict(list);self.co=np.array([len(g) for g in third]);self.cap=4
        for e,raw in enumerate(rows):
            angles=self.angles[e];vs=sorted(t[0] for t in angles);cells=np.zeros((len(raw),8),dtype='int64')
            bonus=np.zeros(len(raw),dtype='int64');perword=[]
            for j,(v,x,y,c) in enumerate(angles):
                a,b,z=(1<<vs.index(t) for t in (v,x,y))
                for bit,shift in [(a,15),(a|b,10),(a|z,5),(a|b|z,0)]:cells[:,bit]=(raw[:,j]>>shift)&31
                if self.extra:bonus+=lookup(*self.rp.proj[e,v],raw[:,j])
                g=self.sites[v];kv,ids=np.unique(g[:,c],return_inverse=True)
                arr=np.full((len(kv),16,self.h),self.missing,dtype='int64')
                np.maximum.at(arr,(ids,g[:,0]),scoring[v])
                perword.append((kv,arr))
            cells[:,0]=39-cells.sum(axis=1);self.maxg[e]=cells[:,0].max()
            if self.extra:bonus-=cells[:,:7]@self.rp.cell[e]
            self.maxrow[e]=bonus.max()
            for j,(v,x,y,c) in enumerate(angles):
                root_word=self.K[e]
                self.sequence[v].append((root_word,e,x>y))
                for word in np.unique(raw[:,j]):
                    idx=raw[:,j]==word;bounds=[]
                    for jj,(other,_,_,_) in enumerate(angles):
                        if jj==j:continue
                        kv,arr=perword[jj];indices=np.searchsorted(kv,np.unique(raw[idx,jj]))
                        bounds.append((other,arr[indices].max(axis=0)))
                    standardized=swap_middle(int(word)) if x>y else int(word)
                    self.match[e,v,standardized]=int(cells[idx,0].max()),int(bonus[idx].max()),bounds
        for j in self.sequence:self.sequence[j].sort()

    def evaluate(self,v,d,w,words):
        seq=self.sequence[v];assert len(seq)==len(words);scores=self.base.copy();maxg=self.maxg.sum();rowval=self.maxrow.sum();donation=0
        fixed=self.rp.unit*w-self.rp.grade[v]*d if self.extra else 0
        for (mask,e,swap),z in zip(seq,words):
            look=self.match.get((e,v,z))
            if look is None:return False
            g,bonus,sup=look;maxg+=g-self.maxg[e];rowval+=bonus-self.maxrow[e]
            for y,upper in sup:np.minimum(scores[y],upper,out=scores[y])
            ab=mask^(1<<v);n2=sum(bool(r&(1<<v)) and (r&ab).bit_count()==1 for r in self.K)
            donation+=3*d+3*(z//32768)-(z%32)-n2
            if self.extra:fixed-=lookup(*self.rp.proj[e,v],np.array([swap_middle(z) if swap else z]))[0]
        target=self.a*(11952-self.rootW-w)+self.b*(6*(56*16-maxg)-self.rootW-donation)
        if self.extra:target=np.r_[target,18480*self.rp.unit-self.rp.const-rowval-fixed]
        ys=np.arange(17)!=v
        remaining=scores[ys]
        # The 16 other ordinary points have aggregate degree 204-d.
        unit=self.prices[0,0]
        priced=remaining[:,:,:,None]-self.degree[:,:,:,None]*self.prices
        top=priced.max(axis=1);value=top.sum(axis=0)+unit*(204-d)
        if d<12 or self.co[v]<self.cap:
            eligible=self.co[ys]>=self.cap
            if not eligible.any():return False
            high=priced[eligible,12:,:,:].max(axis=1);gain=np.max(high-top[eligible],axis=0);value+=gain
        return bool(np.all(value>=target[:,None]))


def reduce(i,source,target):
    stage=Stage(i);counts=[0,0]
    with source.open() as f,target.open('w') as out:
        for line in f:
            v,d,w,n,*r=map(int,line.split());assert len(r)==n;counts[0]+=1
            if stage.evaluate(v,d,w,r):out.write(line);counts[1]+=1
    print(i,'anchor frames',counts,flush=True)
    load_root.cache_clear()
if __name__=='__main__':
    for a in sys.argv[1:]:
        i=int(a);reduce(i,here/f'frames_{i}.txt',here/f'tight_frames_{i}.txt')
