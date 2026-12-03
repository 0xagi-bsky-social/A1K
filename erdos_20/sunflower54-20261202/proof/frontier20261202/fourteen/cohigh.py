"""The heaviest endpoint of a maximum-codegree pair of degree-fourteen points."""
from pathlib import Path
import hashlib,os,re,subprocess,sys
from search import here,prev,raw,src,change,sequence
def build(v):
    ref=here/f'forced{v}.cpp';s=ref.read_text()
    start=s.index('        long double best=1.e100L;');end=s.index('#ifdef DONOR_SELECTION',start)
    s=s[:start]+'''        // Take the maximum codegree among distinct degree-fourteen points.
        // At least one pair co-occurs. Choose a heavier endpoint of a pair attaining it.
        marked=root.roles;partner=14;thresh=1;
        for(int a:marked)assert(cdeg[a]>=1);
'''+s[end:]
    s=change(s,'reciprocal.load(ecap,D,weight(root.f));','reciprocal.load(ecap,D,858);')
    s=change(s,'prices.add(kind,key,degree,w,ecap,D,firstWeight,vp,vq);','prices.add(kind,key,degree,w,ecap,D,858,vp,vq);')
    s=change(s,'w=choice.d==D?min(choice.w,firstWeight):choice.w;','w=choice.w;')
    s=change(s,'vector<int> next(deficit+1,-1000000);','''vector<int> next(deficit+1,-1000000);
            int incidentFirst=df[j],incidentSecond=0;for(int row:fixed)if((row&q)&&(row&(1<<j)))++incidentSecond;''')
    s=change(s,'for(auto choice:it->second)if(choice.d>=lowerDegree&&choice.d<=ecap){','''for(auto choice:it->second)if(choice.d>=lowerDegree&&choice.d<=ecap){
                if(choice.d==14 && max(incidentFirst,incidentSecond)>co)continue;
                if(choice.d==14 && max(incidentFirst,incidentSecond)==co && choice.w>firstWeight)continue;''')
    s=change(s,'if(H.d==D&&secondWeight>firstWeight)return;','''if(H.d==D&&secondWeight>firstWeight)return;
        // If both high endpoints share c rows, at least h-2 further high sites
        // are needed; none can occur c+1 times with either endpoint.
        int maxH=0;for(int h=4;h<=9;h++){
            // Convex lower bound for sum_R binomial(|R intersect B|,2), where |B|=h.
            int z=14*h/55,r=14*h%55;
            int demand=55*z*(z-1)/2+r*z;
            if(demand<=co*h*(h-1)/2)maxH=h;
        }
        if(maxH<4)return;
        int firstMax=0,secondMax=0;
        for(int j=0;j<V-1;j++)if((1<<j)!=q&&df[j]<=co)firstMax++;
        for(int j=0;j<V-1;j++)if(j!=u){
            int c=0;for(int f:H.f)c+=(f>>j)&1;
            secondMax+=c<=co;
        }
        if(min(firstMax,secondMax)<2)return;''')
    if v==17:
        s=change(s,'for(int h=4;h<=9;h++)','for(int h=2;h<=15;h++)')
        s=change(s,'if(maxH<4)return;','if(maxH<2)return;')
        s=change(s,'if(min(firstMax,secondMax)<2)return;','')
    flags=(here/f'forced{v}.flags').read_text().split();flags.remove('DONOR_SELECTION')
    stem='cohigh' if v==18 else 'cohigh17'
    out=here/(stem+'.cpp');out.write_text(s)
    (here/(stem+'.flags')).write_text(' '.join(flags)+'\n')
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],out,'-o',here/stem],check=True)
def run(v,args):
    exe=here/('cohigh' if v==18 else 'cohigh17');board=prev/f'board{v}_general';aux=prev/'single16/reciprocal18' if v==18 else board
    extra=aux if v==18 else aux/'extended_tables'
    paths=[exe,here/f'anchor{v}.txt',*(board/f for f in ('pairwide_links.txt',f'all_two_marks{v}.txt',f'roles_two_marks{v}.txt')),*(aux/k for k in ('reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/k for k in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest() for f in paths)).hexdigest();out=here/(f'cohigh{v}' if v==18 else 'cohigh17_results');out.mkdir(exist_ok=True)
    ids=sequence(v) if args==['all'] else list(map(int,args))
    for i in ids:
        f=out/f'{i}_{key[:16]}.out';j=f.with_suffix('.segments');header=f'{key} 55 14 {i} -1'
        pattern=re.compile(rf'result 55 14 {i} -1 threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open (\d+) peak pool \d+')
        if f.exists() and (lines:=f.read_text().splitlines()) and pattern.fullmatch(lines[-1]):continue
        if not j.exists():j.write_text(header+'\n')
        print('begin',i,flush=True)
        with f.open('w') as o:subprocess.run([exe,'55','14',str(i),'-1'],cwd=board,stdout=o,check=True,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12',SUNFLOWER_SEGMENT_FILE=str(j),SUNFLOWER_SEGMENT_KEY=header))
        last=f.read_text().splitlines()[-1];assert pattern.fullmatch(last),last;print(last,flush=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':build(v)
    else:run(v,sys.argv[2:])
