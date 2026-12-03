"""Use hereditary labeled-corner degree restrictions to choose a necessary second star."""
from pathlib import Path
import os,sys,re,hashlib,subprocess
from search import here,prev,raw,src,change,sequence

def build(v):
    s=(here/f'search{v}.cpp').read_text()
    s=change(s,'constexpr int lowestPartner=9;','constexpr int lowestPartner=12;')
    s=change(s,'#include "donor18.hpp"','#include "../fifteen/mandatory_donor.hpp"')
    s=change(s,'long double best=1.e100L;',f'''long double best=1.e100L;
        bool fromRow=false;vector<pair<int,int>> obligations;
        ifstream input("{here}/mandatory{v}.txt");assert(input);int idx,grade,mask;
        while(input>>idx>>grade>>mask)if(idx==index&&grade)obligations.emplace_back(grade,mask);
        assert(!obligations.empty());''')
    s=change(s,'if(weight>=count&&estimate<best){best=estimate;marked=choice;partner=e;}','''if(weight>=count&&estimate<best){best=estimate;marked=choice;partner=e;fromRow=false;}
            for(auto [floor,subset]:obligations)if(e==floor){
                set<int> positions;for(int j:verts(subset))positions.insert(root.orbit[j]);
                long double cost=0;for(auto [unit,i]:costs)if(positions.count(i))cost+=unit*sizes[i];
                if(cost<best){best=cost;marked.assign(positions.begin(),positions.end());partner=e;fromRow=true;}
            }''')
    s=change(s,'assert(partner<=minimumLower() || D+','assert(fromRow || partner<=minimumLower() || D+')
    if v==18:
        s=change(s,'#include "../../frontier20261127/board17_general/reciprocal.hpp"','#include "reciprocal18.hpp"')
        s=change(s,'#include "../../frontier20261127/board17_general/edge_scores.hpp"','#include "edge18.hpp"')
    c=here/f'forced{v}.cpp';c.write_text(s)
    flags=(here/f'flags{v}.txt').read_text().split()+['GENERAL_RECIPROCAL','RECIPROCAL_PRICES','ROOT_EDGE_SCORES','SECOND_EDGE_SCORES']
    assert 'TRACK_SHORE_PRICES' not in flags
    (here/f'forced{v}.flags').write_text(' '.join(flags)+'\n')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'forced{v}'],check=True)

def run(v,targets):
    board=prev/f'board{v}_general';exe=here/f'forced{v}';nextdir=here/f'force{v}';nextdir.mkdir(exist_ok=True)
    aux=board if v==17 else prev/'single16/reciprocal18'
    extras=aux/'extended_tables' if v==17 else aux
    files=[exe,here/f'mandatory{v}.txt',here/f'anchor{v}.txt',*(board/f for f in ('pairwide_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt','role_score_low.txt')),
           *(aux/k for k in ('reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),
           *(extras/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in files)).hexdigest()
    obligations=[tuple(map(int,s.split())) for s in (here/f'mandatory{v}.txt').open()]
    eligible={i for i,g,m in obligations if g}
    for i in targets:
        if i not in eligible:continue
        expected=re.compile(rf'result 55 14 {i} -1 threshold \d+ alignments \d+ pruned \d+ leaves \d+ colored \d+ open (\d+) peak pool \d+')
        dest=nextdir/f'{i}_{key[:16]}.out'
        if any(f.is_file() and (z:=f.read_text().splitlines()) and expected.fullmatch(z[-1]) for f in [dest,*(here/f'board{v}').glob(f'{i}_*.out')]):continue
        journal=dest.with_suffix('.segments');head=f'{key} 55 14 {i} -1'
        if not journal.exists():journal.write_text(head+'\n')
        print('begin root',i,flush=True)
        with dest.open('w') as out:subprocess.run([exe,'55','14',str(i),'-1'],cwd=board,stdout=out,check=True,
           env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(journal),SUNFLOWER_SEGMENT_KEY=head))
        last=dest.read_text().splitlines()[-1];assert expected.fullmatch(last),last;print(last,flush=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':build(v)
    elif sys.argv[2]=='all':run(v,sequence(v))
    else:run(v,list(map(int,sys.argv[2:])))
