"""No 18-site obstruction with degree at most fifteen and with all fifteen-links nonsplit."""
import json,subprocess,tempfile
from pathlib import Path
import verify_transport as V
import profile_transport as P
ROOT=V.ROOT
def main():
    V.BOARD=18;V.TARGET=12996
    ns=[n for n in V.profiles() if n[16]==0 and n[15]>0]
    inv=sorted({(0,*n[6:10],sum(n[10:])) for n in ns})
    ws=[]
    for f in [ROOT/'board_18/renewed_rays.txt', ROOT/'board_18/no_split/prices.txt']:
        ws.extend(tuple(map(int,l.split())) for l in f.read_text().splitlines())
    ws=list(dict.fromkeys(ws))
    assert all(len(w)==29 and min(w[24:28])>=0 and w[28]==100000 for w in ws)
    print('admissible',len(ns),'inventories',len(inv),'rays',len(ws),flush=True)
    with tempfile.TemporaryDirectory(prefix='large_split15_') as tmp:
        p=Path(tmp)
        (p/'inventories.txt').write_text(''.join(' '.join(map(str,k))+'\n' for k in inv))
        (p/'rays.txt').write_text(''.join(' '.join(map(str,k))+'\n' for k in ws))
        with (p/'marked_sites.txt').open('w') as out:
            from collections import Counter
            for d in range(10,16):
                for l in (ROOT.parent/'stars'/f'eligible_{d}.txt').read_text().splitlines():
                    f=list(map(int,l.split()))
                    stats=[Counter(a&b for b in f if a!=b) for a in f]
                    s=[r[0] for r in stats];t=[sum(v for k,v in r.items() if k.bit_count()==2) for r in stats]
                    if d==15 and max(s)>=8:continue
                    h=max(f).bit_length();data=[d,3*d*d+3*sum(s)-sum(t),h]
                    for j in range(h):
                        r=[i for i in range(d) if f[i]>>j&1];q=len(r)
                        c=sum(3*(23-d-s[i])+t[i] for i in r)
                        ok=sum(1<<(m-6) for m in range(6,10) if q<=m+d-18 and all(2*m-q+d+s[i]+46>=76+t[i] for i in r))
                        data.extend([sum(1<<i for i in r),q,c,ok,ok])
                    print(*data,file=out)
        subprocess.run(['g++','-O3','-std=c++20',str(ROOT/'mark_caps.cpp'),'-o',str(p/'price')],check=True)
        with (p/'caps.txt').open('w') as out:subprocess.run([str(p/'price'),'rays.txt'],cwd=p,stdout=out,stderr=subprocess.DEVNULL,check=True)
        high={}
        for l in (p/'caps.txt').read_text().splitlines():
            if l[:1]=='#':continue
            d,s,*z=map(int,l.split());high[d,tuple(z[:4]),z[4]]=z[5:]
    remaining=[];mx=0
    for n in ns:
        low=n[6:10];h=sum(n[10:]);v=[0]*len(ws)
        for d in range(10,16):
            if n[d]:
                for i,z in enumerate(high[d,low,h]):v[i]+=n[d]*z
        for m,num in enumerate(low,6):
            if not num:continue
            cap=tuple(sum(n[max(10,18+q-m):]) for q in range(1,7))
            for i,w in enumerate(ws):
                z=P.low_price(m,w,cap)
                v[i]+=num*(z if z is not None else -10**18)
        z=min(v);mx=max(mx,z)
        if z>=12996*100000:remaining.append((z,n))
    print('maximum numerator',mx,'denominator 100000','remaining',len(remaining),remaining[:2])
    assert not remaining
if __name__=='__main__':main()
