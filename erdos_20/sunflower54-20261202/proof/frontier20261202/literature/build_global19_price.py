"""Impose the unique sixteen-point and its eight-row ceiling inside an actual nineteen-neighborhood."""
import hashlib,subprocess
from pathlib import Path
p=Path(__file__).resolve().parent
raw=(p/'price_nineteen.cpp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='40f6a661275b1aa5613dd0f27a34f8e25ba199e6f2702554cd6e7b41dcf92cf2'
s=raw.decode()
def sub(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b)
sub('    constexpr int n=19,alpha=20;', '    constexpr int n=19,alpha=20;assert(memberDegree==16&&graphDegree==19);')
sub('(k==1?memberDegree:k==2?6:2)-c', '(k==1?(c>=9?15:16):k==2?6:2)-c')
sub('        int upper=55;', '''        int ordinary=0;for(auto a:traces)if(a.missed)ordinary+=a.cap;
        if(n+alpha+ordinary+min(2,universals)<55)continue;
        Mask peakSites=0;
        for(Mask z=S;z;z&=z-1){
            Mask u=z&-z;int local=popcount(columns[countr_zero(u)]),supply=0;
            if(local>8)continue;
            for(auto a:traces)if(a.t&u)supply+=a.cap;
            if(supply>=16-local)peakSites|=u;
        }
        int upper=55;''')
sub('for(Mask p=C;p;p&=p-1)quota+=memberDegree-popcount(columns[countr_zero(p)]);','for(Mask p=C;p;p&=p-1)quota+=15-popcount(columns[countr_zero(p)]);\n                quota+=bool(peakSites&C);')
src=Path('/tmp/global19_price.cpp');src.write_text(s);exe=Path('/tmp/d2-price-global19')
subprocess.run(['g++','-std=c++20','-O3',str(src),'-o',str(exe)],check=True)
print('constructed',hashlib.sha256(src.read_bytes()).hexdigest(),'binary',hashlib.sha256(exe.read_bytes()).hexdigest())
