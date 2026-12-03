"""Conditional 18-site sweep when every row has at most nineteen disjoint mates."""
from pathlib import Path
import itertools,subprocess,tempfile
from functools import cache
from collections import Counter
import verify_transport as V
ROOT=V.ROOT
@cache
def low_rows(m,available):
    out={}
    for b,W in V.low_rows(m,available):
        h=tuple(b[1:])
        out[h]=max(out.get(h,0),W)
    return list(out.items())
def main():
    p=ROOT/'board18_no20';p.mkdir(exist_ok=True)
    V.BOARD=18;V.TARGET=13344
    profiles=[]
    for ns in V.profiles():
        if 54*ns[6]>14*ns[14]+15*ns[15]+40*int(ns[16]>0):continue
        if any(ns[m] and sum(ns[d]*max(0,min(6,m+d-19)) for d in range(10,17))<3*m for m in range(6,10)):continue
        profiles.append(ns)
    inv=sorted({(s,*n[6:10],sum(n[10:])) for n in profiles for s in range(1+int(n[16]>0))})
    (p/'inventories.txt').write_text(''.join(' '.join(map(str,z))+'\n' for z in inv))
    print('eligible profiles',len(profiles),'inventories',len(inv),flush=True)
    rays=(ROOT/'board18_no20/complete_certificate.txt').read_text()
    (p/'rays.txt').write_text(rays)
    with (p/'marked_sites.txt').open('w') as out:
        for d in range(10,17):
            for l in (ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines():
                f=list(map(int,l.split()));cnt=[Counter(a&b for a in f if a!=b) for b in f]
                s=[q[0] for q in cnt];t=[sum(v for k,v in q.items() if k.bit_count()==2) for q in cnt]
                val=3*d*d+3*sum(s)-sum(t);g=17 if d==16 and val==1008 else d
                z=[g,val,max(f).bit_length()]
                for x in range(z[-1]):
                    ix=[i for i,a in enumerate(f) if a>>x&1];q=len(ix)
                    cost=sum(3*(23-d-s[i])+t[i] for i in ix)
                    opt=[]
                    for sp in [0,1]:
                        good=[m-6 for m in range(6,10) if q<=m+d-19 and all(2*m-q+d+s[i]+46+int(sp and g!=16)>=78+t[i] for i in ix)]
                        opt.append(sum(1<<m for m in good))
                    z += [sum(1<<i for i in ix),q,cost,*opt]
                print(*z,file=out)
    with tempfile.TemporaryDirectory(prefix='sf18_no20_') as tmp:
        binary=Path(tmp)/'price'
        subprocess.run(['g++','-std=c++20','-O3',str(ROOT/'mark_caps.cpp'),'-o',str(binary)],check=True)
        with (p/'caps.txt').open('w') as out:
            subprocess.run([str(binary),'rays.txt'],cwd=p,stdout=out,stderr=subprocess.DEVNULL,check=True)
    weights=[tuple(map(int,l.split())) for l in rays.splitlines()]
    assert all(len(w)==29 and w[28]==100000 and min(w[24:28])>=0 for w in weights)
    assert all(sum(row[1:5])<=7 for row in inv)
    high={}
    for l in (p/'caps.txt').read_text().splitlines():
        if l[:1]=='#':continue
        g,s,*z=map(int,l.split());high[g,s,tuple(z[:4]),z[4]]=z[5:]
    @cache
    def options(m,c):
        vals=[]
        for h,W in low_rows(m,c[0]):
            if all(sum(h[q:])<=z for q,z in enumerate(c)):vals.append((h,W))
        return [max((w[28]*W+w[24+m-6]*(W-27*m)-sum(a*w[6*(m-6)+i] for i,a in enumerate(h)) for h,W in vals),default=-10**18) for w in weights]
    rem=[];top=0;checked=0
    for n in profiles:
        for s in range(1+int(n[16]>0)):
            checked+=1
            v=[0]*len(weights)
            for m in range(6,10):
                if n[m]:
                    c=tuple(sum(n[max(10,19+q-m):]) for q in range(1,7))
                    for i,z in enumerate(options(m,c)):v[i]+=n[m]*z
            for g,num in enumerate(n[10:16]+(s,n[16]-s),10):
                if num:
                    for i,z in enumerate(high[g,s,n[6:10],sum(n[10:])]):v[i]+=num*z
            best=min(v);top=max(top,best)
            if best>=13344*100000:rem.append((best,n[6:],s))
    import json
    (p/'residual.json').write_text(json.dumps(rem))
    print('status count',checked,'maximum numerator',top,'denominator',100000,'surviving statuses',len(rem), sorted(rem,reverse=True)[:3])
    assert not rem
if __name__=='__main__':main()
