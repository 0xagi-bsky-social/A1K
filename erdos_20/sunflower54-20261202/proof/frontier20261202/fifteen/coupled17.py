"""Enforce two full degree words and integer duals for the actual bijection of their coordinates."""
from pathlib import Path
import subprocess,sys,os,hashlib,re
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261127'
h=(p/'isolated_domains.hpp').read_text()
h=h.replace('bool ready=false;', '#include "two_domain_compat.hpp"\n    bool ready=false;')
h=h.replace('int p=z[3];if(d[p]!=15)continue;', 'int p=z[3];').replace('                trip[word(t)].cells','                if(d[p]!=15){donorTrip[d[p]-9][word(t)].cells[d[q]][d[a]]|=1<<d[b];continue;}\n                trip[word(t)].cells')
a=h.index('        array<GradeRows,V> maxWeights;');b=h.index('        allowed[p]=',a)
h=h[:a]+'''        array<GradeRows,V> maxWeights{};donorGrade.fill(0);donorGrade[u]=1<<15;
        for(int y=0;y<V-1;y++)if(y!=atQ){allowed[y]=0;for(int x=0;x<V-1;x++)if(x!=u){
            auto& pw=pairWeight[x][y];pw.fill(0);int& mask=pairGrade[x][y];mask=0;
            if((source[y]>=0&&source[y]!=x)||(source[y]<0&&(common>>x&1)))continue;
            auto pos=tagged.find(ThirdStars::partial(first[y],second[x],firstCommon[y],nextCommon[x]));if(pos==tagged.end())continue;
            for(int d=minimumLower();d<=15;d++)if(pos->second[d]&&(d!=15||!rootD[y])){
                pw[d]=d==15?min(rootWeight,pos->second[d]):pos->second[d];mask|=1<<d;maxWeights[y][d]=max(maxWeights[y][d],pw[d]);}
            donorGrade[x]|=mask;allowed[y]|=mask;
        }if(!allowed[y])return false;}
''' + h[b:]
h=h.replace('bool change=true;while(change){change=false;', 'bool change=true;while(change){change=false;if(!symmetricDegrees(H,u,atQ,change))return false;')
h=h.replace('if(dp[h][loss]>=12228)return true;','if(dp[h][loss]>=12228)return priceBijection(H,u,atQ,rootWeight,donorWeight);')
(p/'coupled17.hpp').write_text(h)
s=(p/'isolated_board17.cpp').read_text().replace('"isolated_domains.hpp"','"coupled17.hpp"').replace('degrees.allowed[j]&','degrees.leafGrade[j]&')
s=s.replace('if(anchor15.full(fixed,D) && capacity(live,fixed)','if(degrees.finishGrade(H,u,q,mapping) && anchor15.full(fixed,D) && capacity(live,fixed)')
a='int y=countr_zero(unsigned(bit));Cost child=bound;';assert s.count(a)==1;s=s.replace(a,'int y=countr_zero(unsigned(bit));if(!degrees.pairGrade[x][y])continue;Cost child=bound;')
a='if(passRow)self(self,depth+1,free^bit,live,child);';assert s.count(a)==1;s=s.replace(a,'if(passRow){if(degrees.bindPrice(x,y,1))self(self,depth+1,free^bit,live,child);degrees.bindPrice(x,y,-1);}')
src=p/'coupled17.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
 src.write_text(s);flags=(p/'degreecover55_17.flags').read_text().split();subprocess.run(['g++','-std=c++20','-O3','-DMATE_CAP=19','-march=native',*['-I'+str(j)for j in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
elif sys.argv[1]=='pilot':
 i=int(sys.argv[2]);args=[exe,'55','15',str(i),'-1',*sys.argv[3:]];subprocess.run(args,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12'),cwd=q/'board17_general',check=True)
else:
 raw=(p/'isolated_board.py').read_text()
 raw=raw.replace("stem=p/f'isolated_board{v}'","stem=p/'coupled17'").replace("base=p/f'no_pair_","base=p/f'coupled_")
 sys.argv=sys.argv[:1]+['17']+sys.argv[1:];exec(compile(raw,str(p/'isolated_board.py'),'exec'),{'__file__':str(p/'isolated_board.py'),'__name__':'__main__'})
