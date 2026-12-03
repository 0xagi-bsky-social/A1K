from pathlib import Path
from search import here,prev,raw,src,change,sequence
import hashlib,os,re,subprocess,sys
def build(v):
    name='cohigh' if v==18 else 'cohigh17'
    s=(here/(name+'.cpp')).read_text()
    s=change(s,'struct Search {','#include "polar.hpp"\nstruct Search {\n    PeakDomains polar;int primaryId=0,secondaryId=0;')
    s=change(s,'secondWeight=weight(H.f);','''secondWeight=weight(H.f);
        if(!polar.prepare(primaryId,countr_zero(unsigned(q)),secondaryId,u))return;''')
    s=change(s,'reciprocal.load(ecap,D,858);',f'primaryId=index;polar.load("{here}/polar{v}.txt");\n        reciprocal.load(ecap,D,858);')
    s=change(s,'for(const Template& h:all)if(h.d>=partner&&h.d<=ecap&&h.span<=V-1){','int id=-1;for(const Template& h:all)if(h.d==14){++id;if(h.span>V-1)continue;secondaryId=id;')
    s=change(s,'auto visit=[&](auto&& self,int depth,int free,Bits live', '''unsigned atAnchor=polar.initial;
            for(int x:labels)atAnchor&=polar.compatible[x][countr_zero(unsigned(mapping[x]))];
            if(!atAnchor)continue;
            auto visit=[&](auto&& self,int depth,int free,unsigned grades,Bits live''')
    s=change(s,'leaves++;maxpool=', 'if(!polar.complete(mapping,H.span,free,grades)){pruned++;fixed.resize(base);return;}\n                    leaves++;maxpool=')
    s=change(s,'mapping[x]=bit;','unsigned narrowed=grades&polar.compatible[x][countr_zero(unsigned(bit))];if(!narrowed)continue;mapping[x]=bit;')
    s=s.replace('self(self,depth+1,free^bit,live','self(self,depth+1,free^bit,narrowed,live')
    s=change(s,'visit(visit,0,full^p^q^actual,initial','visit(visit,0,full^p^q^actual,atAnchor,initial')
    c=here/f'polar_search{v}.cpp';c.write_text(s)
    flags=(here/(name+'.flags')).read_text().split()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'polar_search{v}'],check=True)
def run(v,ids,skip=True,engine="polar"):
    exe=here/(f'polar_search{v}' if engine=='polar' else f'{engine}{v}');board=prev/f'board{v}_general';aux=board if v==17 else prev/'single16/reciprocal18';extra=aux/'extended_tables' if v==17 else aux
    files=[exe,*([here/f'polar{v}.txt'] if engine=='polar' else []),here/f'anchor{v}.txt',*(board/k for k in ('pairwide_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt')),*(aux/k for k in ('reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in files)).hexdigest()
    dest=here/f'{engine}{v}_results';dest.mkdir(exist_ok=True);other=here/('cohigh18' if v==18 else 'cohigh17_results')
    for i in ids:
        f=dest/f'{i}_{key[:14]}.out';j=f.with_suffix('.segments');head=f'{key} 55 14 {i} -1'
        pattern=re.compile(rf'result 55 14 {i} -1 threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open (\d+) peak pool \d+')
        if any(p.is_file() and (s:=p.read_text().splitlines()) and (m:=pattern.fullmatch(s[-1])) and m[1]=='0' for p in ([f,*other.glob(f'{i}_*.out')] if skip else [f])):continue
        if not j.exists():j.write_text(head+'\n')
        print('begin',i,flush=True)
        with f.open('w') as out:subprocess.run([exe,'55','14',str(i),'-1'],stdout=out,cwd=board,check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(j),SUNFLOWER_SEGMENT_KEY=head))
        last=f.read_text().splitlines()[-1];assert pattern.fullmatch(last);print(last,flush=True)
if __name__=='__main__':
    v=int(sys.argv[1])
    if sys.argv[2]=='build':build(v)
    elif sys.argv[2]=='all':run(v,sequence(v))
    else:run(v,list(map(int,sys.argv[2:])),False)
