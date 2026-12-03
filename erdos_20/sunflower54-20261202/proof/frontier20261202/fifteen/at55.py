"""Complete-root physical search at order 55 on seventeen or eighteen actual sites."""
from pathlib import Path
import ast,hashlib,os,re,subprocess,sys

here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
base=q/'board18_general'
raw=q.parent/'frontier20261120_push/next'
out=here
coupled='--coupled' in sys.argv
forced='--forced' in sys.argv
prefix='forced55' if forced else ('coupled55' if coupled else 'physical55')

def change(s,a,b):
    assert s.count(a)==1,a
    return s.replace(a,b)

def build(v):
    s='#include <cstdint>\n'+(base/'higher18.cpp').read_text()
    s=change(s,'assert(N==56&&V==18&&15<=D&&D<=17&&5<=minimumLower()&&minimumLower()<=minimumUpper()&&minimumUpper()<=12);',
        'assert(N==55&&(V==17||V==18)&&D==15&&minimumLower()==6&&minimumUpper()==12);')
    s=change(s,'if(n==55)edges=min(edges,546);','if(n==55)edges=min(edges,544);')
    s=change(s,'if(limit>61)return false;','if(limit>60)return false;')
    s=change(s,'#ifdef PARTNER11\nconstexpr int lowestPartner=11;',
        '#ifdef PARTNER10\nconstexpr int lowestPartner=10;\n#elif defined(PARTNER11)\nconstexpr int lowestPartner=11;')
    s=change(s,'struct Search {','#include "anchor16.hpp"\n#include "exchange_colors.hpp"\nstruct Search {\n    Anchor16 anchor15;')
    s=change(s,'F.clear();A.clear();cross.clear();',f'anchor15.setup("{here}/anchor55_15.txt",f,1<<point);\n        F.clear();A.clear();cross.clear();')
    s=change(s,'compatible++;','compatible++;if(!anchor15.anchor(H,u,mapping,q))continue;')
    s=change(s,'if(capacity(live,fixed)','if(anchor15.full(fixed,D) && capacity(live,fixed)')
    s=change(s,'                            ExactTail tail;', 
        '                            if(sunflower_colors::Rules(fixed,p,q,ext).improves(4096,2))pass=false;\n                        }\n                        if(pass){\n                            ExactTail tail;')
    if coupled and v==18:
        s=change(s,'#include "../../frontier20261127/board17_general/reciprocal.hpp"','#include "reciprocal18.hpp"')
        s=change(s,'#include "../../frontier20261127/board17_general/edge_scores.hpp"','#include "edge18.hpp"')
    if forced:
        # The row certificate supplies alternative mandatory choices for the second site.
        s=change(s,'long double best=1.e100L;',
          f'long double best=1.e100L; bool rowProof=false; vector<pair<int,int>> compulsory;\n'
          f'        ifstream proof("{out}/mandatory.txt"); assert(proof); int ni,requiredDegree,mask;\n'
          f'        while(proof>>ni>>requiredDegree>>mask)if(ni==index)compulsory.emplace_back(requiredDegree,mask);\n'
          f'        assert(!compulsory.empty());')
        s=change(s,'if(weight>=count&&estimate<best){best=estimate;marked=choice;partner=e;}',
          '''if(weight>=count&&estimate<best){best=estimate;marked=choice;partner=e;rowProof=false;}
            for(auto [grade,mask]:compulsory)if(grade>=e){
                set<int> selected;for(int j:verts(mask))selected.insert(root.orbit[j]);
                long double cost=0.;
                for(auto [unit,i]:costs)if(selected.count(i))cost+=unit*sizes[i];
                if(cost<best){best=cost;marked.assign(selected.begin(),selected.end());partner=e;rowProof=true;}
            }''')
        s=change(s,'assert(partner<=minimumLower() || D+','assert(rowProof || partner<=minimumLower() || D+')
        donor=(base/'donor18.hpp').read_text()
        donor=change(donor,'std::array<std::vector<int>,2> dp, next;','std::array<std::vector<int>,4> dp, next;')
        donor=change(donor,'for(int f=0;f<2;f++)','for(int f=0;f<4;f++)')
        donor=change(donor,'for(int flag=0;flag<2;flag++)','for(int flag=0;flag<4;flag++)')
        donor=change(donor,'int f=flag || j<=minimumUpper();','int f=flag | int(j<=minimumUpper()) | ((mark.count(i)&&j>=partner)?2:0);')
        donor=change(donor,'dp[1][deficit]','dp[3][deficit]')
        header=out/'mandatory_donor.hpp'
        header.write_text(donor)
        s=change(s,'#include "donor18.hpp"',f'#include "{header}"')
    src=out/f'{prefix}_{v}.cpp';src.write_text(s)
    tree=ast.parse((base/'build_higher18.py').read_text())
    flags=next(node.value.func.value.value.split() for node in tree.body if isinstance(node,ast.Assign) and getattr(node.targets[0],'id',None)=='flags')
    flags=[f for f in flags if not f.startswith(('BOARD_SIZE=','PARTNER'))]+[f'BOARD_SIZE={v}','PARTNER10','SEGMENT_JOURNAL']
    if forced:flags[flags.index('PARTNER10')]='PARTNER12'
    if coupled:
        flags += ['GENERAL_RECIPROCAL','RECIPROCAL_PRICES','ROOT_EDGE_SCORES','SECOND_EDGE_SCORES','LOCAL_SHORE12','ALL_TWELVE_CLOSED']
    assert 'TRACK_SHORE_PRICES' not in flags
    cmd=['g++','-std=c++20','-O3','-march=native',*['-I'+str(p) for p in (base,q/'single16',q/'single16/reciprocal18',raw)],*['-D'+f for f in flags],str(src),'-o',str(out/f'{prefix}_{v}')]
    subprocess.run(cmd,check=True)
    (out/f'{prefix}_{v}.flags').write_text(' '.join(flags)+'\n')

def run(v,ids):
    exe=out/f'{prefix}_{v}';board=q/f'board{v}_general'
    inputs=[exe,out/'anchor55_15.txt',*(board/f for f in ('pairwide_links.txt' if forced else 'all_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt','role_score_low.txt'))]
    if forced:inputs.append(out/'mandatory.txt')
    if coupled:
        rec=board if v==17 else q/'single16/reciprocal18'
        extras=rec/'extended_tables' if v==17 else rec
        inputs += [rec/'edge_scores.txt',rec/'reciprocal_15.txt',rec/'reciprocal_15_graphs.txt',extras/'reciprocal_15_corners.txt',extras/'reciprocal_15_weights.txt']
    h=hashlib.sha256()
    for f in inputs:
        with f.open('rb') as fp:
            for part in iter(lambda:fp.read(1<<20),b''):h.update(part)
    digest=h.hexdigest()
    for i in ids:
        pre=out/f'55_{v}_{i}_{digest[:12]}';log=pre.with_suffix('.out')
        key=f'{digest} 55 15 {i} -1';resume=pre.with_suffix('.segments')
        terminal=rf'result 55 15 {i} -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open \d+ peak pool \d+'
        if log.exists() and re.search(terminal+'$',log.read_text()):continue
        if not resume.exists():resume.write_text(key+'\n')
        env=dict(os.environ,SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(resume),SUNFLOWER_SEGMENT_KEY=key)
        print('starting',v,i,flush=True)
        with log.open('w') as fp:subprocess.run([exe,'55','15',str(i),'-1'],cwd=board,env=env,stdout=fp,check=True)
        last=log.read_text().splitlines()[-1];assert re.fullmatch(terminal,last),last
        print(last,flush=True)
if __name__=='__main__':
    args=[s for s in sys.argv[1:] if s not in ('--coupled','--forced')]
    v=int(args[0]);assert v in (17,18)
    if args[1]=='build':build(v)
    else:run(v,map(int,args[1:]))
