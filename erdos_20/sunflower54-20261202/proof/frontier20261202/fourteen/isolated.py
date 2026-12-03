"""A highest-weight fourteen-point whose whole maximum class is pairwise nonincident."""
from pathlib import Path
import hashlib,sys,os,re,subprocess
from search import here,prev,raw,src,change,sequence
def build():
    s=(here/'forced17.cpp').read_text()
    header=(here.parent/'fifteen/mandatory_donor.hpp').read_text()
    header=change(header,'for(int i:root.roles)if(kind[i]==k){','for(int i:root.roles)if(t.d!=14 && kind[i]==k){')
    (here/'isolated_donor.hpp').write_text(header)
    s=change(s,'#include "../fifteen/mandatory_donor.hpp"','#include "isolated_donor.hpp"')
    s=change(s,'minimumLower()==9&&minimumUpper()==12','minimumLower()==10&&minimumUpper()==12')
    s=change(s,'for(auto choice:it->second)if(choice.d>=lowerDegree&&choice.d<=ecap){','''for(auto choice:it->second)if(choice.d>=lowerDegree&&choice.d<=ecap){
                if(choice.d==14 && df[j])continue;''')
    a=s.index('        long double best=1.e100L;');b=s.index('#ifdef DONOR_SELECTION',a)
    s=s[:a]+'''        // At most three maxima and total incidence 220 on seventeen sites.
        // Consequently at most four sites have degree at most twelve.
        vector<pair<long double,int>> cost;
        for(int i:root.roles){
            int used=0;for(int r:root.f)if((r>>i)&1)used|=r^(1<<i);
            int labels=pop(used);long double v=0;
            for(const auto& h:all)if(h.d==13&&h.span<V)for(int u:h.roles){
                int n=0,m=0;for(int r:h.f)if(r>>u&1){n++;m|=r^(1<<u);}
                if(n!=cdeg[i]||pop(m)!=labels)continue;
                long double e=1;for(int t=0;t<h.span-1-labels;t++)e*=V-2-labels-t;v+=e;
            }
            cost.push_back({v/sizes[i],i});
        }
        sort(cost.begin(),cost.end());int vertsChosen=0;
        for(auto [money,i]:cost){marked.push_back(i);vertsChosen+=sizes[i];if(vertsChosen>=5)break;}
        assert(vertsChosen>=5);partner=13;thresh=7;
        for(int i:marked)thresh=min(thresh,cdeg[i]);
''' + s[b:]
    s=change(s,'for(const Template& h:all)if(h.d>=partner&&h.d<=ecap&&h.span<=V-1){','for(const Template& h:all)if(h.d==13&&h.span<=V-1){')
    c=here/'isolated17.cpp';c.write_text(s);flags=(here/'forced17.flags').read_text().split()
    (here/'isolated17.flags').write_text(' '.join(flags)+'\n')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/'isolated17'],check=True)
def run(args):
    exe=here/'isolated17';board=prev/'board17_general';extra=board/'extended_tables'
    allfiles=[exe,here/'anchor17.txt',*(board/k for k in ('pairwide_links.txt','all_two_marks17.txt','roles_two_marks17.txt','role_score_low.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in allfiles)).hexdigest()
    out=here/'isolated17_results';out.mkdir(exist_ok=True);ids=sequence(17) if args==['all'] else list(map(int,args))
    for i in ids:
        f=out/f'{i}_{key[:16]}.out';j=f.with_suffix('.segments');header=f'{key} 55 14 {i} -1'
        pattern=re.compile(rf'result 55 14 {i} -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open (\d+) peak pool \d+')
        # An independently completed unrestricted highest-weight case implies the isolated case.
        anyroot=[f,*(here/'force17').glob(f'{i}_*.out'),*(here/'board17').glob(f'{i}_*.out')]
        if any(t.exists() and (s:=t.read_text().splitlines()) and (m:=pattern.fullmatch(s[-1])) and m[1]=='0' for t in anyroot):continue
        if not j.exists():j.write_text(header+'\n')
        print('begin',i,flush=True)
        with f.open('w') as o:subprocess.run([exe,'55','14',str(i),'-1'],cwd=board,stdout=o,check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='10',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(j),SUNFLOWER_SEGMENT_KEY=header))
        last=f.read_text().splitlines()[-1];assert pattern.fullmatch(last),last;print(last,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:run(sys.argv[1:])
