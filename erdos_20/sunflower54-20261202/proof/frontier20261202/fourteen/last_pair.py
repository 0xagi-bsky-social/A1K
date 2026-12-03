"""Search 17-site maximum-fourteen families with no nineteen-neighborhood, by marked peak rows."""
from collections import defaultdict,Counter
from pathlib import Path
import hashlib,os,re,subprocess,sys
from search import here,raw,prev,src,change
def build():
    s=(here/'any_pair.cpp').read_text()
    s=change(s,'int debugTemplate=-1;','int debugTemplate=-1;vector<unsigned> markedCompanions;')
    s=change(s,'marked={pt};partner=14;thresh=1;', '''marked={pt};partner=14;thresh=1;
        markedCompanions.assign(all.size(),0);ifstream file(getenv("SUNFLOWER_MARKED_DOMAIN"));assert(file);
        string line;bool terminal=false,any=false;
        while(getline(file,line)){assert(!terminal);istringstream row(line);string first;row>>first;
            if(first=="complete"||first=="excluded"){int rootId;row>>rootId;assert(rootId==index);if(first=="excluded")assert(!any);terminal=true;continue;}
            int pt0=stoi(first),id,u;row>>id>>u;assert(row&&pt0>=0&&pt0<V-1&&id>=0&&id<int(all.size())&&u>=0&&u<all[id].span);
            if(pt0==pt)markedCompanions[id]|=1u<<u;any=true;}
        assert(terminal);''')
    s=change(s,'for(int u:h.roles)match(h,u);','for(int u:h.roles)if((markedCompanions[&h-all.data()]>>u)&1)match(h,u);')
    s=change(s,'if(debugTemplate>=0&&int(&h-all.data())!=debugTemplate)continue;','if(!markedCompanions[&h-all.data()])continue;')
    flags=(here/'cohigh17.flags').read_text().split()+['MATE_CAP=18']
    flags.remove('SEGMENT_JOURNAL')
    f=here/'last_pair.cpp';f.write_text(s)
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+v for v in flags],f,'-o',here/'last_pair'],check=True)
def run(c,hs):
    from itertools import combinations
    source=raw/'pairwide_links.txt';allLinks=[list(map(int,l.split()))for l in source.open()]
    roots=[r[1:]for r in allLinks if r[0]==14];board=prev/'board17_general';out=here/'last_pair_results';out.mkdir(exist_ok=True)
    for h in hs:
        unresolved=[];ncol=0;calls=Counter()
        for i,K in enumerate(roots):
            degree=[sum(e>>j&1 for e in K)for j in range(16)]
            keep=[j for j,d in enumerate(degree)if d<=c];masks=set()
            for pts in combinations(keep,h-1):
                m=sum(1<<j for j in pts);score=sum(12//(1+(m&e).bit_count())for e in K)
                if score*h<=660:masks.add(m)
            if not masks:continue
            ncol+=len(masks);table=here/f'role14_18_{i}.txt'
            lines=table.read_text().splitlines()if table.is_file()else []
            if not lines or lines[-1] not in (f'complete {i}',f'excluded {i}'):unresolved.append(i);continue
            if lines[-1]==f'excluded {i}':calls['locally impossible root']+=len(masks);continue
            possible=defaultdict(set)
            for l in lines[:-1]:
                j,t,u=map(int,l.split())
                if allLinks[t][0]==14:possible[j].add((t,u))
            impossible={m for m in masks if any(degree[j] and not possible[j] for j in range(16)if m>>j&1)}
            calls['absent peak pair']+=len(impossible);masks-=impossible
            while masks:
                marks=[j for j in range(16)if degree[j]and any(m>>j&1 for m in masks)]
                assert marks
                key=hashlib.sha256((here/'last_pair').read_bytes()+table.read_bytes()).hexdigest()[:14]
                def path(j):return out/f'{i}_{j}_{key}.out'
                def pattern(j):return rf'result 55 14 {i} {j} threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+'
                def prior(j):
                    for f in (path(j),here/f'any_pair_results/{i}_{j}.out'):
                        if f.is_file()and re.fullmatch(pattern(j),f.read_text().strip()):return True
                    return False
                j=max(marks,key=lambda j:(prior(j),sum(m>>j&1 for m in masks)*max(1,degree[j])**3/(1+len(possible[j])),-j))
                group={m for m in masks if m>>j&1}
                if not prior(j):
                    with path(j).open('w') as stream:subprocess.run([here/'last_pair','55','14',str(i),str(j)],cwd=board,stdout=stream,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_MARKED_DOMAIN=str(table)),check=True)
                    assert prior(j)
                masks-=group;calls['physical pairs']+=len(group)
            print('closed',c,h,i,'colorings cumulative',ncol,'pending',len(unresolved),flush=True)
        print('end',c,h,'colorings',ncol,'closed categories',dict(calls),'missing tables',unresolved,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
