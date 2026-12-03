"""Use a certified donor cover for the complete two-star extension search."""
import hashlib
import os
import subprocess
import sys
from descend import here,rec,ord17,b18,compile_cpp
from coverage import digest


def build():
    s=(here/'order55.cpp').read_text()
    a=s.index('        long double best=1.e100L;\n',s.index('        vector<int> marked;'))
    b=s.index('        if(pt==-2){',a)
    s=s[:a]+'''        const char* donor_file=getenv("SUNFLOWER_ROOT_COVER");
        if(!donor_file)throw runtime_error("missing root donor cover");
        ifstream cover(donor_file);assert(cover);
        int coordinate,donorDegree,donorWeight;thresh=7;partner=lowestPartner;
        while(cover>>coordinate>>donorDegree>>donorWeight){
            assert(find(root.roles.begin(),root.roles.end(),coordinate)!=root.roles.end());
            assert(cdeg[coordinate]>=1&&donorDegree>=lowestPartner&&donorDegree<=ecap);
            assert(donor.required.emplace(coordinate,donorDegree,donorWeight).second);
            thresh=min(thresh,cdeg[coordinate]);
        }
        if(!cover.eof()||donor.required.empty())throw runtime_error("invalid root donor cover");
        marked=root.roles;
#ifdef DONOR_SELECTION
'''+s[b:]
    f=here/'covered.cpp';f.write_text(s)
    compile_cpp(f,(here/'order55_11.flags').read_text().split())


def run(root):
    cover=here/f'donors_{root}.txt'
    from local_donors import verify
    verify(root)
    exe=here/'covered'
    files=[exe,cover,here/'exact55.txt',here/'roles55.txt',here/'domain55.txt',
           ord17/'anchor_pair19.txt',ord17/'shared_pair19.txt',b18/'role_score_low.txt',
           b18/'all_links.txt',rec/'edge_scores.txt',*(rec/f'reciprocal_15{x}.txt' for x in ('','_graphs','_corners','_weights'))]
    key=hashlib.sha256(b''.join(digest(f) for f in files)).hexdigest()
    token=f'{key} 55 16 {root} -1';f=here/f'covered_{root}_{key[:12]}'
    seg=f.with_suffix('.segments')
    if not seg.exists():seg.write_text(token+'\n')
    print('start',root,flush=True)
    with f.with_suffix('.out').open('w') as out:
        subprocess.run([exe,'55','16',str(root),'-1'],cwd=b18,stdout=out,check=True,env=dict(os.environ,
            SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12',SUNFLOWER_ROOT_COVER=str(cover),
            SUNFLOWER_SEGMENT_FILE=str(seg),SUNFLOWER_SEGMENT_KEY=token))
    print(f.with_suffix('.out').read_text().splitlines()[-1],flush=True)


if __name__=='__main__':
    for a in sys.argv[1:]:
        if a=='build':build()
        else:run(int(a))
