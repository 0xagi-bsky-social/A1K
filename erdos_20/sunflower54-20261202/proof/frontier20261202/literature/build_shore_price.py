"""Extend the frozen nineteen-row price checker to eighteen using the elementary R(3,3) bound."""
from pathlib import Path
import hashlib,subprocess
p=Path(__file__).resolve().parent
raw=(p/'price_nineteen.cpp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='40f6a661275b1aa5613dd0f27a34f8e25ba199e6f2702554cd6e7b41dcf92cf2'
s=raw.decode()
def sub(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b)
sub('constexpr int n=19,alpha=20;', '''const int n=argc>3?stoi(argv[3]):19,alpha=20;
    assert(n==18||n==19);const int universalCap=n==18?5:2;''')
sub('if(!missed)++universals;','if(!missed)universals+=cap;')
sub('else ++uni;','else uni+=a.cap;')
sub('min(uni,2)','min(uni,universalCap)')
assert s.count('min(2,universals)')==2
s=s.replace('min(2,universals)','min(universalCap,universals)')
sub('        static array<unsigned,1u<<14> bad{};', '''        bool fullRowCloses=false;
        for(Mask h:H){
            int bound=n+graphDegree;
            for(Mask z=h;z;z&=z-1)bound+=memberDegree-popcount(columns[countr_zero(z)]);
            if(bound<55){fullRowCloses=true;break;}
        }
        if(fullRowCloses)continue;
        static array<unsigned,1u<<14> bad{};''')
sub('        int upper=55;', '''        int plane=n+alpha+min(universalCap,universals);
        for(auto a:traces)if(a.missed)plane+=a.cap;
        if(plane<55)continue;
        int upper=55;''')
out=Path('/tmp/shore_price1819.cpp');out.write_text(s);exe=Path('/tmp/d2-price1819')
subprocess.run(['g++','-std=c++20','-O3',str(out),'-o',str(exe)],check=True)
print('source',hashlib.sha256(out.read_bytes()).hexdigest(),'binary',hashlib.sha256(exe.read_bytes()).hexdigest())
