"""Cache compatibility with the fixed star. The DFS order and all emitted bytes are preserved."""
from pathlib import Path
import hashlib,subprocess,sys
p=Path(__file__).resolve().parent
raw=(p/'shore20_independent.cpp').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='33cbca662054c0b5ed82a4f54af1e7e5024379a2da7085e0274b0e8c46e42e7a'
s=raw.decode()
target=int(sys.argv[2]) if len(sys.argv)>2 else 19
assert target in (18,19)
def sub(a,b):
    global s
    assert s.count(a)==1
    s=s.replace(a,b)
sub('if(d==10&&target==20&&otherCap==10&&canonical)',f'if(d==10&&target=={target}&&otherCap==10&&canonical)')
sub('        int maximumWeight=0;', '''        array<unsigned short,1u<<satelliteCount> rowIndex{};
        for(unsigned i=0;i<available.size();i++)rowIndex[available[i]]=i;
        vector<vector<unsigned char>> fixedPair(available.size(),vector<unsigned char>(available.size()));
        for(unsigned i=0;i<available.size();i++)for(unsigned j=0;j<i;j++){
            auto a=available[i],b=available[j];
            if((a&b)&&none_of(fixed.begin(),fixed.end(),[a,b](S h){return bad(h,a,b);}))
                fixedPair[i][j]=fixedPair[j][i]=1;
        }
        int maximumWeight=0;''')
sub('S t=pool[j];if(!(r&t))continue;\n                    if(none_of(chosen.begin(),chosen.end(),[r,t](S e){return bad(e,r,t);}))next.push_back(t);','S t=pool[j];if(!fixedPair[rowIndex[r]][rowIndex[t]])continue;\n                    if(none_of(chosen.begin()+d,chosen.end(),[r,t](S e){return bad(e,r,t);}))next.push_back(t);')
satellites=int(sys.argv[1]) if len(sys.argv)>1 else 12
assert satellites in (12,13)
if satellites==13:
    sub('            if(!missing){','''            if(!missing){
                if(any_of(left.begin(),left.end(),[&](int n){return n==otherCap;}))return false;''')
    sub('            int slots=allowedAtCap<0?', '''            S uncovered=0;
            for(int v=0;v<satelliteCount;v++)if(left[v]==otherCap){
                if(!supply[v])return false;
                uncovered|=1u<<v;
            }
            if(popcount(uncovered)>4*missing)return false;
            int slots=allowedAtCap<0?''')
    sub('                S r=pool[i];','''                S r=pool[i];
                if(popcount(uncovered&~r)>4*(missing-1))continue;''')
assert target==19 or satellites==12
out=Path('/tmp/eighteen_focused.cpp' if target==18 else '/tmp/nineteen_fast.cpp' if satellites==12 else '/tmp/nineteen_fast13.cpp');out.write_text(s)
exe=Path('/tmp/d2gen18-focused' if target==18 else '/tmp/d2gen19-fast' if satellites==12 else '/tmp/d2gen14-fast')
flags=['-DSHORE_P10'] if satellites==12 else []
subprocess.run(['g++','-std=c++20','-O3',f'-DSHORE_SATELLITES={satellites}','-DSHORE_AUTOS',*flags,str(out),'-o',str(exe)],check=True)
print('source',hashlib.sha256(out.read_bytes()).hexdigest(),'binary',hashlib.sha256(exe.read_bytes()).hexdigest())
