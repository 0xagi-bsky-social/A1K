"""Resume full lifted roots with disjoint, independently committed restricted computations."""
from pathlib import Path
import hashlib,json,os,subprocess,sys
from coverage import here,b18,ord17,rec,key,digest
from frame_cover import verify
from priority_search import choose
from anchor_frames import build as frame_table
from row_consistency import load_root
from descend import replace_once,compile_cpp

def build():
    for low in (11,12):
        s=(here/f'partial{low}.cpp').read_text()
        s=replace_once(s,'    SegmentJournal journal;', '    SegmentJournal journal;std::set<std::pair<int,int>> imported;')
        s=replace_once(s,'        journal.begin();','''        journal.begin();const char* other=getenv("SUNFLOWER_IMPORTED_SEGMENTS");assert(other);
        std::ifstream load(other);assert(load);int earlierRole,earlierTemplate;
        while(load>>earlierRole>>earlierTemplate)assert(imported.emplace(earlierRole,earlierTemplate).second);
        assert(load.eof());''')
        s=replace_once(s,'                if(journal.take(i,hindex,old)){','''                if(imported.erase({i,hindex}))continue;
                if(journal.take(i,hindex,old)){''')
        s=replace_once(s,'        if(!journal.prior.empty())throw','        assert(imported.empty());if(!journal.prior.empty())throw')
        header=(here/'partial_caps.hpp').read_text().replace('    std::vector<Pattern> possible;', '    std::array<int,1<<17> rowLimit{};std::vector<Pattern> possible;')
        header=replace_once(header,'[k];m.upper[a][b][c]=z;','[k];z=std::min(z,rowLimit[s]+1);m.upper[a][b][c]=z;')
        (here/'certified_partial_caps.hpp').write_text(header)
        s=replace_once(s,'#include "partial_caps.hpp"','#include "certified_partial_caps.hpp"')
        s=replace_once(s,'localMate.load();secondary.load();','''localMate.load();secondary.load();
        const char* refined=getenv("SUNFLOWER_REFINED_ROWS");assert(refined);std::ifstream data(refined);assert(data);
        int word,k,ceiling,num=0;while(data>>word>>k>>ceiling){assert(word>0&&word<(1<<17)&&pop(word)==4&&k==localMate.miss[word]&&ceiling<=localMate.cap[word]&&(ceiling==-1||ceiling>=k));
            secondary.rowLimit[word]=ceiling;localMate.cap[word]=std::max(0,ceiling);++num;}assert(data.eof()&&num==2380);''')
        s=replace_once(s,'Bits initial;initial.set();vector<int> fixed=F;', 'Bits initial;initial.set();for(int z=0;z<int(A.size());z++)if(secondary.rowLimit[A[z]]<0)initial.reset(z);vector<int> fixed=F;')
        p=here/f'certified{low}.cpp';p.write_text(s);compile_cpp(p,(here/f'order55_{low}.flags').read_text().split())

def readprior(i):
    meta=here/f'old_parts_{i}.json'
    if not meta.exists():
        parts=sorted(here.glob(f'shore_{i}_*.segments'));assert len(parts)<=1
        chosen=parts[0] if parts else None
        case={}
        if chosen is not None:
            oldfiles=[Path(x) for x in chosen.with_suffix('.inputs').read_text().splitlines()]
            assert len(oldfiles)==17 and oldfiles[0].name in ('priced11','priced12')
            c=key(oldfiles);lines=chosen.read_text().splitlines()
            assert chosen.name==f'shore_{i}_{c[:12]}.segments' and lines[0]==f'{c} 55 16 {i} -1'
            case={'prior':str(chosen),'sha':digest(chosen).hex(),'input_sha':c,'old_inputs':[str(x) for x in oldfiles]}
        meta.write_text(json.dumps(case,indent=2)+'\n')
    case=json.loads(meta.read_text());tokens=[];counts=[0]*6
    if case:
        p=Path(case['prior']);assert digest(p).hex()==case['sha']
        inputs=list(map(Path,case['old_inputs']));assert key(inputs)==case['input_sha']
        for l in p.read_text().splitlines()[1:]:
            q,h,*n=map(int,l.split());assert len(n)==6 and min(n)>=0 and n[4]==0;tokens.append((q,h))
            for j in range(5):counts[j]+=n[j]
            counts[5]=max(counts[5],n[5])
        assert len(tokens)==len(set(tokens))
    expected=''.join(f'{q} {h}\n' for q,h in sorted(tokens));ids=here/f'old_keys_{i}.txt'
    if ids.exists():assert ids.read_text()==expected
    else:ids.write_text(expected)
    return meta,ids,case,len(tokens),counts

def run(i):
    pre,ids,prior,nt,ct=readprior(i)
    if (here/f'class_keys_{i}.json').exists():
        verify(i);cover=here/f'class_donors_{i}.txt';frames=here/f'class_frames_{i}.txt';g=min(int(l.split()[1]) for l in cover.open())
    else:
        code,cover,g=choose(i);frames=here/(f'{code}_frames_{i}.txt' if code else f'frames_{i}.txt')
        if not frames.exists():frame_table(i,kind=code)
    low=11 if g==11 else 12
    from refine_slices import make
    refined=make(i);exe=here/f'certified{low}';m=here/f'mate_bound_{i}.txt';c=here/f'secondary_caps_{i}.bin'
    files=[exe,cover,frames,m,c,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',
           b18/'role_score_low.txt',b18/('all_links.txt' if low==11 else 'pairwide_links.txt'),rec/'edge_scores.txt',
           *(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights')),pre,ids,refined]
    if prior:assert list(map(str,files[1:17]))==prior['old_inputs'][1:]
    sha=key(files);tag=f'{sha} 55 16 {i} -1';prefix=here/f'mixed_{i}_{sha[:12]}';seg=prefix.with_suffix('.segments')
    if not seg.exists():seg.write_text(tag+'\n')
    prefix.with_suffix('.inputs').write_text(''.join(str(x)+'\n' for x in files))
    print('starting',i,'imported whole branches',nt,'prior totals',ct,flush=True);load_root.cache_clear()
    with prefix.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(i),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
            SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),SUNFLOWER_ROOT_FRAMES=str(frames),
            SUNFLOWER_MATE_BOUNDS=str(m),SUNFLOWER_SECONDARY_ROWS=str(c),SUNFLOWER_IMPORTED_SEGMENTS=str(ids),SUNFLOWER_REFINED_ROWS=str(refined),
            SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=tag))
    print('finished remaining',i,prefix.with_suffix('.out').read_text().splitlines()[-1],flush=True)

if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':build()
        else:run(int(a))
