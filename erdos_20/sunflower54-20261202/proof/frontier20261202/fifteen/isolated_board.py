"""Whole-board traversal assuming that no two maximum-degree points occur together."""
from pathlib import Path
import subprocess,sys,os,hashlib,re
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261127';v=int(sys.argv[1]);stem=p/f'isolated_board{v}'
if sys.argv[2]=='build':
    s=(p/f'degreecover55_{v}.cpp').read_text()
    def edit(a,b):
        global s
        assert s.count(a)==1,a;s=s.replace(a,b)
    old='minimumLower()=='+('6' if v==17 else '7')+'&&minimumUpper()==12'
    edit(old,'minimumLower()==9&&minimumUpper()==12')
    edit('if(n==55)edges=min(edges,544);','if(n==55)edges=min(edges,521);')
    h=(p/'low_peak_domains.hpp').read_text()
    h=h.replace('int cap=stoi(getenv("SUNFLOWER_PAIR_CAP"));','int cap=0;')
    h=h.replace('if(d!=15||otherCodegree<=cap)','if(d!=15||H.d!=15||otherCodegree<=cap)')
    h=h.replace('for(auto& r:dp)if(r[loss]>=11952)return true;return false;','for(int h=0;h<=2;h++)if(dp[h][loss]>=12228)return true;return false;')
    h=h.replace('if(rootD[y]>cap)maxW[15]=0;','if(rootD[y]>cap)maxW[15]=0;maxW[15]=min(maxW[15],rootWeight);')
    (p/'isolated_domains.hpp').write_text(h)
    dh=(p/'mandatory_donor.hpp').read_text().replace('t.d<=U){','t.d<U){')
    assert 't.d<U){' in dh;(p/'isolated_donor.hpp').write_text(dh)
    edit('mandatory_donor.hpp','isolated_donor.hpp')
    edit('struct Search {','#include "isolated_domains.hpp"\nstruct Search {\n    DegreeDomains degrees;')
    edit('        anchor15.setup(',f'        degrees.setup(f,"{p}/cells55_m15_d19.bin");\n        anchor15.setup(')
    edit('            if(!eligible)continue;', '''            if(!eligible)continue;
            if(!degrees.check(H,u,mapping,q,anchor15,firstSlice,qproj,commonVertex,qcommon,firstWeight,secondWeight))continue;''')
    edit('            if(can[j]<lo[j]', '''            int degreeFloor=deg[j]+must[j],degreeCeiling=deg[j]+can[j];
            unsigned supported=degrees.allowed[j]&((1u<<(min(16,degreeCeiling)+1))-1);
            if(degreeFloor>15||!(supported>>degreeFloor))return false;
            if(can[j]<lo[j]''')
    edit('return count>=12?std::min(MATE_CAP,18):MATE_CAP;', 'return count>=12?std::min(MATE_CAP,18):count>=11?std::min(MATE_CAP,19):MATE_CAP;')
    edit('for(const auto& h:all)if(h.d>=e&&h.d<=ecap&&h.span<V)', 'for(const auto& h:all)if(h.d>=e&&h.d<ecap&&h.span<V)')
    edit('for(const Template& h:all)if(h.d>=partner&&h.d<=ecap&&h.span<=V-1)', 'for(const Template& h:all)if(h.d>=partner&&h.d<ecap&&h.span<=V-1)')
    src=stem.with_suffix('.cpp');src.write_text(s)
    flags=(p/f'degreecover55_{v}.flags').read_text().split()
    subprocess.run(['g++','-std=c++20','-O3','-DMATE_CAP=19','-march=native',*['-I'+str(j)for j in(q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(stem)],check=True)
else:
    b=q/f'board{v}_general';r=b if v==17 else q/'single16/reciprocal18';more=r/'extended_tables' if v==17 else r
    inputs=[stem,p/'anchor55_15.txt',p/f'role_cover{v}.txt',p/'cells55_m15_d19.bin',*(b/f for f in('pairwide_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt','role_score_low.txt')),r/'edge_scores.txt',r/'reciprocal_15.txt',r/'reciprocal_15_graphs.txt',more/'reciprocal_15_corners.txt',more/'reciprocal_15_weights.txt']
    h=hashlib.sha256()
    for f in inputs:
        with f.open('rb')as s:
            for block in iter(lambda:s.read(1<<20),b''):h.update(block)
    digest=h.hexdigest()
    whole=set()
    for f in p.glob(f'55_{v}_*_*.out'):
        m=re.fullmatch(r'result 55 15 (\d+) -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+\s*',f.read_text())
        if m:whole.add(int(m[1]))
    want=[int(t) for t in sys.argv[2:]] if sys.argv[2]!='rest' else [i for i in range(67)if i not in whole]
    for i in want:
        base=p/f'no_pair_{v}_{i}_{digest[:12]}';out=base.with_suffix('.out');seg=base.with_suffix('.segments');key=f'{digest} 55 15 {i} -1'
        if out.exists()and re.search('open 0 peak pool [0-9]+\\s*$',out.read_text()):continue
        if not seg.exists():seg.write_text(key+'\n')
        env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=key)
        print('begin',v,i,flush=True)
        with out.open('w')as log:subprocess.run([stem,'55','15',str(i),'-1'],env=env,cwd=b,stdout=log,check=True)
        print('finished',v,i,out.read_text().splitlines()[-1],flush=True)
