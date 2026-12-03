"""Unordered-weight physical endpoint search at a designated incident pair of degree-fourteen sites."""
from collections import defaultdict
import hashlib,os,re,subprocess,sys
from search import here,raw,prev,src,change
def build():
    s=(here/'cap521.cpp').read_text()
    a=s.index('        if(H.d==D&&secondWeight>firstWeight)return;');b=s.index('\n#endif',a)
    s=s[:a]+'        // Both endpoints are specified; their weights and co-occurrence need no extremal ordering.\n'+s[b:]
    s=change(s,'if(choice.d==14 && max(incidentFirst,incidentSecond)>co)continue;','')
    s=change(s,'if(choice.d==14 && max(incidentFirst,incidentSecond)==co && choice.w>firstWeight)continue;','')
    s=change(s,'marked=root.roles;partner=14;thresh=1;','assert(pt>=0&&pt<root.span);marked={pt};partner=14;thresh=1;')
    flags=(here/'cohigh17.flags').read_text().split()+['MATE_CAP=19']
    flags.remove('SEGMENT_JOURNAL')
    assert 'RELAX_LAST_DP'in flags and not {'TRACK_SHORE_PRICES','LOCAL_SHORE12'}&set(flags)
    assert 'constexpr int lowestPartner=12;'in s
    f=here/'any_pair.cpp';f.write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+v for v in flags],f,'-o',here/'any_pair'],check=True)
def run(h):
    roots=[list(map(int,l.split()[1:]))for l in (raw/'pairwide_links.txt').open()if l.startswith('14 ')]
    data=defaultdict(set);base=here.parent/'colored14'
    for line in (base/f'cheap{h}.txt').open():
        i,m,c=map(int,line.split());assert h*c<=660;data[i].add(m)
    out=here/'any_pair_results';out.mkdir(exist_ok=True);exe=here/'any_pair';board=prev/'board17_general'
    total=0
    for i,masks in data.items():
        K=roots[i];used=0
        for t in K:used|=t
        deg=[sum(t>>j&1 for t in K)for j in range(16)]
        while masks:
            sites=[j for j in range(16)if used>>j&1 and any(m>>j&1 for m in masks)]
            assert sites
            j=max(sites,key=lambda j:(deg[j],sum(m>>j&1 for m in masks),-j))
            removed={m for m in masks if m>>j&1};assert removed
            result=out/f'{i}_{j}.out';pat=rf'result 55 14 {i} {j} threshold 1 alignments (\d+) pruned \d+ leaves (\d+) colored \d+ open 0 peak pool \d+'
            if not result.exists() or not re.fullmatch(pat,result.read_text().strip()):
                with result.open('w')as f:subprocess.run([exe,'55','14',str(i),str(j)],cwd=board,stdout=f,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12'),check=True)
            mt=re.fullmatch(pat,result.read_text().strip());assert mt;total+=len(removed)
            print('h',h,'root',i,'ordinary label',j,'codegree',deg[j],'covered colorings',len(removed),'alignments',mt[1],'leaves',mt[2],flush=True)
            masks-=removed
    print('complete',h,'all root markings',total,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:
        for h in map(int,sys.argv[1:]):run(h)
