"""Specialize the two-full-star enumerator to two compulsory degree-fourteen row corners."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

P=Path(__file__).resolve().parent; common=P.parent.parent/'frontier20261120_push/next'
source=(common/'pair14.cpp').read_text()
def replace(old,new):
    global source
    assert source.count(old)==1,old
    source=source.replace(old,new)

# Other degree-14 points can have larger weight than these two distinguished
# sites. The search may still order the selected pair by their actual weight.
replace('reciprocal.load(ecap,D,weight(root.f));','reciprocal.load(ecap,D,858);')
replace('prices.add(kind,key,degree,w,ecap,D,firstWeight,vp,vq);','prices.add(kind,key,degree,w,ecap,D,858,vp,vq);')
replace('struct Search {', '#include "lowtwo.hpp"\nstruct Search {')
start=source.index('        long double best=1.e100L;')
end=source.index('        for(int i:marked){\n#else',start)
source=source[:start]+'''        if(N!=56||D!=14||V!=17)throw logic_error("wrong restricted parameters");
        partner=14;
        for(int i:root.roles){
            bool ok=false;for(int r:root.f)if((r>>i&1)&&lowToken(root.f,r))ok=true;
            if(ok)marked.push_back(i);
        }
        thresh=0;
'''+source[end:]
replace('        if(shared!=co)return;', '''        if(shared!=co)return;
        array<vector<pair<int,int>>,3> sourceCorners;
        for(int t:H.f)if(t&(1<<u)){int k=lowToken(H.f,t);if(k)sourceCorners[k].push_back({t,0});}
        bool useful=false;
        for(int row:F)if(row&q){int k=lowToken(rootTriples,row^p);if(k&&!sourceCorners[k].empty())useful=true;}
        if(!useful)return;
''')
replace('    int N,D,q,co,thresh,', '    vector<int> rootTriples;\n    int N,D,q,co,thresh,')
replace('        F.clear();A.clear();','        rootTriples=f;F.clear();A.clear();')
replace('            compatible++;','''            int eligibleLow=0;array<int,V> qdeg{};
            for(int t:H.f)for(int x:verts(t))++qdeg[x];
            for(int k=1;k<=2;k++)for(auto [r,unused]:sourceCorners[k]){
                int image=move(r);if(lowToken(rootTriples,(image^p)|q)!=k)continue;
                for(int x:verts(r^(1<<u))){
                    int y=countr_zero(unsigned(mapping[x])),both=0;
                    for(int row:F)both+=(row&q)&&(row&mapping[x]);
                    if(df[y]+qdeg[x]-both<=2)eligibleLow|=mapping[x];
                }
            }
            if(!eligibleLow)continue;
            compatible++;''')
replace('                    if(capacity(live,fixed)', '''                    int eligible=eligibleLow;
                    for(int bits=eligibleLow;bits;bits&=bits-1){
                        int site=bits&-bits,count=0;for(int row:fixed)count+=bool(row&site);
                        if(count>2)eligible^=site;
                    }
                    if(!eligible){fixed.resize(base);return;}
                    if(capacity(live,fixed)''')
# ExactTail is unchanged. If the weaker tail has an extension, report it for
# literal follow-up. A zero result already rules out the stronger low-site case.
flags=(P/'build.sh').read_text().split("search='")[1].split("'")[0].split()
flags.remove('-DDONOR_SELECTION')
with TemporaryDirectory() as tmp:
    cpp=Path(tmp)/'restricted.cpp';cpp.write_text(source)
    run(['g++','-O3','-march=native','-std=c++20',*flags,'-DPARTNER12','-DGENERAL_RECIPROCAL','-DRECIPROCAL_PRICES','-DROOT_EDGE_SCORES','-DSECOND_EDGE_SCORES','-DLOCAL_SHORE12','-DALL_TWELVE_CLOSED','-DTRACK_SHORE_PRICES','-I',common,'-I',P,cpp,'-o','/tmp/sun17_lowtwo_nov27'],check=True)
