"""Select donors by complete shared-row signatures, with invariance under the full root group."""
from collections import defaultdict,deque
import json
import numpy as np
import sys
from row_consistency import here,load_root,trial,all_roots
from outer_sym import generators
from anchor_frames import swap_middle
from reprice import RowPrice
from local_donors import table


def swapped(a):return (a//32768)*32768+(a//32%32)*1024+(a//1024%32)*32+a%32


class FrameBank:
    def __init__(self,i):
        self.i=i;root=all_roots()[i];gens=generators(root)
        # Cost files list all physically possible templates and their actual
        # marked embeddings. Costs only choose the candidate proof.
        root_sites,rows,angles=load_root(i);orbit,_,_=table(i);fs=[]
        with (here/f'frame_cost_{i}.txt').open() as f:
            for j in range(17):
                ids=list(map(int,next(f).split()));assert ids[0]==j;n=ids[1];nn=ids[-1]
                arr=np.loadtxt(f,max_rows=nn,ndmin=2) if nn else np.empty((0,3+3*n))
                fs.append(arr)
        self.ids=[];self.cost={};self.forms=defaultdict(set);index={};self.role=[]
        for v,g in enumerate(root_sites):
            if v>=len(orbit) or (g.shape[1]-2)//3<3:
                self.ids.append(np.zeros(len(g),dtype='int32'));continue
            anchor=orbit[v];mapping=[]
            for e,t in enumerate(angles):
                for x,a,b,c in t:
                    if x==v:mapping.append(((c-4)//3,a,b))
            mapping.sort();initial=(v,tuple((a,b) for __,a,b in mapping));queue=deque([initial]);seen={initial};trans=set()
            while queue:
                point,positions=queue.popleft()
                if point==anchor:
                    spec=sorted((((1<<point)|(1<<a)|(1<<b)),j,a>b) for j,(a,b) in enumerate(positions))
                    trans.add(tuple((j,sw) for _,j,sw in spec))
                for perm in gens:
                    h=(perm[point],tuple((perm[a],perm[b]) for a,b in positions))
                    if h not in seen:seen.add(h);queue.append(h)
            assert trans
            def canonical(arr):
                original=arr[:,4:2+3*len(mapping):3].astype('int32');assert original.shape[1]==len(mapping)
                inv=swapped(original);best=None
                for orient in trans:
                    a=np.column_stack([inv[:,j] if flip else original[:,j] for j,flip in orient])
                    if best is None:best=a;continue
                    equal=np.ones(len(arr),dtype=bool);less=np.zeros(len(arr),dtype=bool)
                    for j in range(a.shape[1]):
                        less|=equal&(a[:,j]<best[:,j]);equal&=(a[:,j]==best[:,j])
                    best[less]=a[less]
                return np.column_stack((arr[:,:2].astype('int32'),best))
            mask=g[:,0]>=11;ids=np.zeros(len(g),dtype='int32')
            if not mask.any():self.ids.append(ids);continue
            gs=g[mask];values,back=np.unique(canonical(gs),axis=0,return_inverse=True)
            seq=[]
            for z in values.tolist():
                k=(anchor,*z)
                if k not in index:index[k]=len(index)+1
                seq.append(index[k])
            ids[mask]=np.array(seq,dtype='int32')[back];self.ids.append(ids)
            if v!=anchor:continue
            raw=fs[v]
            if not len(raw):continue
            cv=canonical(raw);sorted_view=sorted((((1<<v)|(1<<a)|(1<<b)),j,a>b) for j,a,b in mapping)
            lit=raw[:,4:2+3*len(mapping):3].astype('int32');inv=swapped(lit)
            lit=np.column_stack([inv[:,j] if flip else lit[:,j] for _,j,flip in sorted_view])
            for key,vec,budget in zip(cv.tolist(),lit.tolist(),raw[:,-1].tolist()):
                tag=index[(v,*key)];self.cost[tag]=self.cost.get(tag,0.)+budget
                self.forms[tag].add((v,key[0],key[1],len(vec),*vec))
        self.classes={n:k for k,n in index.items()};assert set(self.cost)==set(index.values())
        self.curve=None
        if (here/f'mate_transport_{i}_c11_k4_holes.npz').exists():self.curve=RowPrice(i,4)
        print('built',i,len(self.classes),'invariant donor frames',flush=True)

    def test(self,chosen):
        active=np.zeros(len(self.classes)+1,dtype=bool);active[list(chosen)]=True
        groups=[~active[x] for x in self.ids]
        a=trial(self.i,15,True,profiles=groups,force_high=4)
        if len(a)!=3:return True,str(a)
        if self.curve is not None:
            z=self.curve.ceiling(a)
            return z<18480*self.curve.unit,str(z)
        return False,'positive domains'

    def select(self):
        order=sorted(self.cost,key=lambda x:(self.cost[x],x))
        n=len(order);lo=0;hi=n
        assert self.test(order)[0]
        while lo+1<hi:
            m=(lo+hi)//2
            if self.test(order[:m])[0]:hi=m
            else:lo=m
        keep=set(order[:hi])
        print('threshold',self.i,hi,n,'cost',int(sum(self.cost[t] for t in keep)),flush=True)
        for prefix in ('','high_','priced_'):
            path=here/f'{prefix}donors_{self.i}.txt'
            if not path.exists():continue
            marks={tuple(map(int,l.split())) for l in path.open()}
            candidate={tag for tag,key in self.classes.items() if key[:3] in marks}
            if (sum(self.cost[t] for t in candidate)<sum(self.cost[t] for t in keep) and self.test(candidate)[0]):
                keep=candidate
        order=sorted(keep,key=lambda x:(self.cost[x],x));hi=len(order)
        print('starting cover',self.i,hi,'cost',int(sum(self.cost[t] for t in keep)),flush=True)
        for size in (8,24,60):
            block=max(1,hi//size)
            for j in range(hi,0,-block):
                group=keep.intersection(order[max(0,j-block):j])
                if group and self.test(keep-group)[0]:keep.difference_update(group)
        structured=defaultdict(set)
        for t in keep:structured[self.classes[t][:2]].add(t)
        for g in sorted(structured.values(),key=lambda g:-sum(self.cost[t] for t in g)):
            if self.test(keep-g)[0]:keep-=g
        a=self.test(keep);assert a[0]
        words=sorted(t for c in keep for t in self.forms[c])
        with (here/f'class_frames_{self.i}.txt').open('w') as f:
            for z in words:print(*z,file=f)
        with (here/f'class_donors_{self.i}.txt').open('w') as f:
            for z in sorted({q[:3] for q in words}):print(*z,file=f)
        (here/f'class_keys_{self.i}.json').write_text(json.dumps([list(self.classes[c]) for c in sorted(keep)])+'\n')
        print('chosen',self.i,'classes',len(keep),'patterns',len(words),'cost',int(sum(self.cost[c] for c in keep)),a,flush=True)

def verify(i):
    bank=FrameBank(i);ids={v:k for k,v in bank.classes.items()}
    keys={ids[tuple(z)] for z in json.loads((here/f'class_keys_{i}.json').read_text())}
    passed,why=bank.test(keys);assert passed,why
    expected=sorted(t for k in keys for t in bank.forms[k])
    actual=[tuple(map(int,l.split())) for l in (here/f'class_frames_{i}.txt').open()];assert expected==actual
    ds={tuple(map(int,l.split())) for l in (here/f'class_donors_{i}.txt').open()};assert ds=={q[:3] for q in actual}
    print('verified class cover',i,len(ds),len(actual),why,flush=True)
    load_root.cache_clear()
if __name__=='__main__':
    for a in sys.argv[2:]:
        i=int(a)
        if sys.argv[1]=='verify':verify(i)
        else:FrameBank(i).select();load_root.cache_clear()
