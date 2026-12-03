"""Physical sweep at codegree three or lower, using degree synchronization, at most six peaks, and the eleven-miss bound."""
from pathlib import Path
import subprocess,os,sys,re
import adjacent_fifteens as basis
here=basis.here;q=basis.q
def build(v):
    header=(here/'degree_domains.hpp').read_text()
    header=header.replace('bool ready=false;', 'bool ready=false; int cap=stoi(getenv("SUNFLOWER_PAIR_CAP")); array<int,V> rootD{};')
    header=header.replace('faces.clear();for(int e:root){','rootD.fill(0); for(int r:root)for(int a:verts(r))++rootD[a]; faces.clear();for(int e:root){')
    header=header.replace('if(d[i]+d[j]<max(19,16+k))ok=false;', 'if(d[i]+d[j]<max(19,16+k)||(d[i]==15&&d[j]==15&&k>cap))ok=false;')
    header=header.replace('array<GradeRows,V> maxWeights;', 'array<GradeRows,V> maxWeights; array<int,V> donorD{};for(int row:H.f)for(int a:verts(row))++donorD[a];')
    header=header.replace('int mark){','int mark,int otherCodegree){')
    header=header.replace('d<=15;d++)maxW[d]=max', 'd<=15;d++)if(d!=15||otherCodegree<=cap)maxW[d]=max')
    header=header.replace('nextCommon[source[y]]);','nextCommon[source[y]],donorD[source[y]]);').replace('add(empty,0);','add(empty,0,0);').replace('nextCommon[x]);','nextCommon[x],donorD[x]);')
    header=header.replace('allowed[y]=0;for(int d=','if(rootD[y]>cap)maxW[15]=0; allowed[y]=0;for(int d=')
    header=header.replace('maxW[15]=min(maxW[15],rootWeight);','')
    a=header.index('        constexpr int bad=-100000;')
    b=header.index('    }\n};',a)
    header=header[:a]+'''        constexpr int bad=-100000;array<array<int,56>,5> dp,next;
        for(auto& r:dp)r.fill(bad);dp[0][0]=rootWeight+donorWeight;
        int loss=15*(V-1)+H.d-220;
        for(int y=0;y<V-1;y++)if(y!=atQ){for(auto& r:next)r.fill(bad);
            for(int m=allowed[y];m;m&=m-1){int d=countr_zero(unsigned(m)),inc=(d==15);
                for(int h=0;h+inc<5;h++)for(int j=0;j+15-d<=loss;j++)if(dp[h][j]!=bad)
                    next[h+inc][j+15-d]=max(next[h+inc][j+15-d],dp[h][j]+maxWeights[y][d]);
            }dp=next;}
        for(auto& r:dp)if(r[loss]>=11952)return true;return false;
'''+header[b:]
    hfile=here/'low_peak_domains.hpp';hfile.write_text(header)
    s=(here/f'all_high_pairs{v}.cpp').read_text()
    def edit(a,b):
        nonlocal s
        assert s.count(a)==1,a;s=s.replace(a,b)
    edit('struct Search {','#include "low_peak_domains.hpp"\nstruct Search {\n    DegreeDomains degrees;')
    edit('        anchor15.setup(',f'        degrees.setup(f,"{q}/triple_moments/cells_55_15_18.bin");\n        anchor15.setup(')
    edit('            if(!eligible)continue;', '''            if(!eligible)continue;
            if(!degrees.check(H,u,mapping,q,anchor15,firstSlice,qproj,commonVertex,qcommon,firstWeight,secondWeight))continue;''')
    edit('            if(can[j]<lo[j]', '''            int degreeFloor=deg[j]+must[j],degreeCeiling=deg[j]+can[j];
            unsigned supported=degrees.allowed[j]&((1u<<(min(16,degreeCeiling)+1))-1);
            if(degreeFloor>15||!(supported>>degreeFloor))return false;
            if(can[j]<lo[j]''')
    edit('return count>=12?std::min(MATE_CAP,18):MATE_CAP;', 'return count>=12?std::min(MATE_CAP,18):count>=11?std::min(MATE_CAP,19):MATE_CAP;')
    src=here/f'low_high_pairs{v}.cpp';src.write_text(s);exe=src.with_suffix('')
    flags=(here/f'degreecover55_{v}.flags').read_text().split()
    flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
    subprocess.run(['g++','-std=c++20','-O3','-march=native',*['-I'+str(z)for z in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
def run(v,co):
    for prev in range(6,co,-1):
        rootset={int(l.split()[0]) for l in (here/f'paired_fifteens_co{prev}.txt').open()}
        for v0 in (17,18):
            for i in rootset:
                assert re.search(r'open 0 peak pool \d+\s*$',(here/f'allpair_{v0}_{prev}_{i}.out').read_text())
    table=basis.prepare(co);roots=sorted({int(l.split()[0])for l in table.read_text().splitlines()})
    for i in roots:
        fn=here/f'allpair_{v}_{co}_{i}.out'
        if fn.exists() and 'result 55 15 ' in fn.read_text():continue
        with fn.open('w')as out:subprocess.run([here/f'low_high_pairs{v}','55','15',str(i),'-1'],stdout=out,cwd=q/f'board{v}_general',check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='8',SUN18_MINIMUM_UPPER='12',SUNFLOWER_HIGH_PAIRS=str(table),SUNFLOWER_PAIR_CAP=str(co)))
        print('sites',v,'codegree',co,fn.read_text().strip(),flush=True)
if __name__=='__main__':
    v=int(sys.argv[1])
    if sys.argv[2]=='build':build(v)
    else:run(v,int(sys.argv[2]))
