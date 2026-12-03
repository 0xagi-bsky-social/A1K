"""Physical specialization for a pair of three-neighbor peaks in a hypothetical four-peak configuration."""
from pathlib import Path
import subprocess,os,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261127'
v=int(sys.argv[1]);base=p/f'low_high_pairs{v}.cpp';stem=p/f'four_peak_sweep{v}';op=sys.argv[2]
if op=='build':
    header=(p/'low_peak_domains.hpp').read_text().replace('otherCodegree<=cap','otherCodegree==1').replace('rootD[y]>cap','rootD[y]!=1').replace('for(auto& r:dp)if(r[loss]>=11952)return true;return false;','return dp[2][loss]>=11952;')
    assert 'return dp[2][loss]>=11952;' in header;(p/'four_peak_domains.hpp').write_text(header)
    src=base.read_text().replace('"low_peak_domains.hpp"','"four_peak_domains.hpp"')
    at='        std::array<int,columns> required{};';assert src.count(at)==1
    src=src.replace(at,'''        vector<int> candidates;
        for(int j=0;j<V-1;j++)if((1<<j)!=q&&degrees.rootD[j]==1&&(degrees.allowed[j]>>15&1)){
            int n=0,t=0;for(int r:fixed)if(r>>j&1){n+=(r&q)!=0;t+=((r&q)!=0)&&((r&p)!=0);}
            if(n==1&&!t)candidates.push_back(j);}
        bool possible=false;for(auto a:candidates)for(auto b:candidates)if(a<b){
            bool triple=false;for(int r:fixed)if((r>>a&1)&&(r>>b&1))triple=true;if(triple)continue;
            int ca=(live&has[a]&~has[b]).count(),cb=(live&has[b]&~has[a]).count();
            if(ca>=13&&cb>=13)possible=true;
            if(ca>=12&&cb>=12&&(live&has[a]&has[b]).any()&&(live&~has[a]&~has[b]).any())possible=true;}
        if(!possible)return false;
'''+at)
    srcfile=stem.with_suffix('.cpp');srcfile.write_text(src)
    flags=(p/f'degreecover55_{v}.flags').read_text().split();flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
    subprocess.run(['g++','-std=c++20','-O3','-march=native',*['-I'+str(j)for j in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(srcfile),'-o',str(stem)],check=True)
else:
    table=p/'four_peak_singleton_pairs.txt';root=sorted({int(l.split()[0])for l in table.read_text().splitlines()})
    for i in root:
        out=p/f'four_peak_{v}_{i}.out'
        if out.exists() and 'open 0 peak pool ' in out.read_text():continue
        env=dict(os.environ,SUN18_MINIMUM_LOWER='8',SUN18_MINIMUM_UPPER='12',SUNFLOWER_HIGH_PAIRS=str(table),SUNFLOWER_PAIR_CAP='1')
        with out.open('w') as s:subprocess.run([stem,'55','15',str(i),'-1'],stdout=s,cwd=q/f'board{v}_general',env=env,check=True)
        print(v,i,out.read_text().strip(),flush=True)
