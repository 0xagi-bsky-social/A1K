"""Independent six-site seed orbit census and integer table join for K20,3."""
from collections import Counter
from hashlib import sha256
from itertools import combinations,permutations,product
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import json,sys
import numpy as np
from hull_price import context,exact,P
from narrow_price import replay
from six_three import system
from six_three_join import build

def orbits():
    seeds=[H for H,_,_ in json.loads((P/'fullcaps_20_6_3.json').read_text())]
    labels={}
    for i,H in enumerate(seeds):
        for pi in permutations(range(6)):
            word=tuple(sorted(sum(1<<pi[j] for j in range(6) if a>>j&1)for a in H))
            assert labels.setdefault(word,i)==i
    all_boards=list(combinations((a for a in range(64)if a.bit_count()==4),3));valid={h for h in all_boards if not(h[0]&h[1]==h[0]&h[2]==h[1]&h[2])}
    assert len(all_boards)==455 and len(valid)==435 and valid==set(labels)
    print('raw boards',len(all_boards),'sunflower-free',len(valid),'orbit lengths',list(sorted(Counter(labels.values()).items())),flush=True)

def prices():
    for i in range(4):
        folder,H,ts,c=context(i,6,3)
        if i<2:
            for h in H:c.append(([j for j,t in enumerate(ts) if (t&h).bit_count()>=2],13-sum((a&h).bit_count()>=2 for a in H)))
            c.append(([j for j,t in enumerate(ts) if t.bit_count()==3],17))
            b,d,w=json.loads((folder/f'{i}.scalar.json').read_text());assert replay(len(ts),c,d,w)==b<34*d
        else:
            _,_,_,c,tab,tri=system(i);b,d,w,eta=json.loads((folder/f'{i}.high-2.json').read_text())
            assert min(eta[-1])>=0 and exact(len(ts),c,tab+[tri],d,w,eta)==b
            if i==2:assert b<34*d
        print('board',i,H,'signed bound',b,d,flush=True)

def join():
    path=P/'pointpoly_6_3/3.two_hubs.in';old=path.read_bytes();build();assert path.read_bytes()==old
    lines=iter(path.read_text().splitlines());rd=lambda:list(map(int,next(lines).split()))
    n,k,nc,nt=rd();ts=rd();H=rd();cap=np.array(rd());cuts=[]
    for _ in range(nc):
        size,b,*J=rd();assert size==len(J);cuts.append((J,b))
    tables=[]
    for _ in range(nt):
        m,l=rd();groups=[]
        for z in range(m):
            s,*J=rd();assert s==len(J);groups.append(J)
        patterns=np.asarray([rd()for z in range(l)],dtype=np.uint8).reshape(l,m)
        tables.append((groups,patterns))
    stops=[(a,b)for a,b in combinations(range(n),2) if ts[a].bit_count()==3 and ts[b].bit_count()==3 and not(ts[a]&ts[b])]
    ordered=sorted(cuts,key=lambda z:(z[1],len(z[0])))
    def valid(A):
        A=A[np.max(A-cap,axis=1,initial=0)==0]
        for a,b in stops:A=A[(A[:,a]==0)|(A[:,b]==0)]
        for j,t in enumerate(ts):
            if t.bit_count()<2:continue
            J=[i for i,u in enumerate(ts) if (t&u).bit_count()>=2];lim=13-sum((h&t).bit_count()>=2 for h in H)
            A=A[(A[:,j]==0)|(np.sum(A[:,J],axis=1)<=lim)]
        for J,b in ordered:A=A[np.sum(A[:,J],axis=1)<=b]
        return A
    hub=[]
    for p,(J,V) in zip((4,5),tables[-2:]):
        assert all(len(j)==1 for j in J) and sorted(j[0]for j in J)==[i for i,t in enumerate(ts)if t>>p&1]
        rows=np.zeros((len(V),n),dtype=np.uint8);rows[:,[j[0]for j in J]]=V;hub.append(rows)
    both=[j for j,t in enumerate(ts) if (t&48)==48];outer=[j for j,t in enumerate(ts) if not(t&48)]
    chunks=[]
    for x in hub[0]:
        ok=np.all(x[both]==hub[1][:,both],axis=1);A=np.maximum(x,hub[1][ok]);chunks.append(A[np.sum(A,axis=1)<=34])
    partial=valid(np.vstack(chunks));sums=partial.sum(axis=1);possible=list(product(*(range(1+cap[j])for j in outer)))
    tail=np.zeros((len(possible),n),dtype=np.uint8);tail[:,outer]=possible;tail=valid(tail);mass=tail.sum(axis=1)
    chunks=[];total=0
    for s in sorted(set(sums)):
        a=partial[sums==s];b=tail[mass==34-int(s)];total+=len(a)*len(b)
        # Each pair here independently gives one compatible histogram.
        for i in range(0,len(a),128):
            chunks.append((a[i:i+128,None,:]+b[None,:,:]).reshape(-1,n))
    A=valid(np.vstack(chunks));print('matched hub states',list(map(len,hub)),'partials',len(partial),'joined',total,'capacity survivors',len(A),flush=True)
    def words(M):
        return np.ascontiguousarray(M,dtype=np.uint8).view(np.dtype((np.void,M.shape[1]))).ravel()
    for J,V in sorted(tables[:-2],key=lambda x:len(x[1])):
        proj=np.stack([A[:,q].sum(axis=1)for q in J],axis=1);A=A[np.isin(words(proj),words(V))]
    prev={tuple(map(int,l.split()[1:]))for l in (P/'six_three_join.log').read_text().splitlines()if l.startswith('survivor ')}
    assert len(A)==len(prev)==16 and {tuple(a)for a in A}==prev
    sizes=Counter();q=7
    for row in A:
        assert row[ts.index(q)]>0
        covered=int(sum(row[j]for j,t in enumerate(ts)if t&q))+sum(bool(h&q)for h in H);sizes[covered]+=1;assert covered<29
    print('16 residual histograms, triple 012 union counts',sorted(sizes.items()),'valid families',0,flush=True)

if __name__=='__main__':orbits();prices();join()
