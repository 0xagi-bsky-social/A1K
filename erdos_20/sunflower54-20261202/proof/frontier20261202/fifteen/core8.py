"""Compare complete neighbor links after superimposing all the sites of selected small cores."""
from pathlib import Path
import subprocess,sys,itertools,os
here=Path(__file__).resolve().parent
orig=(here/'grade8_cross.cpp').read_text()
def rep(a,b):
    global orig
    assert orig.count(a)==1,a
    orig=orig.replace(a,b)
rep('int V=stoi(argv[1]),mode=stoi(argv[2]);','int V=stoi(argv[1]),mode=stoi(argv[2]);int core=stoi(getenv("SUNFLOWER_SATELLITE_CORE"));')
rep('auto& star=highLinks[role.ix];int target=0;','auto& star=highLinks[role.ix];int target=0;')
rep('                    for(int z:labels){','''                    int extra=(core>>y&1)?(core&~near[y]&~(1<<y)):0;
                    auto extendCore=[&](auto&& go,int todo,int unused)->void{
                        if(todo){int b=todo&-todo,j=countr_zero(unsigned(b));bool padded=false;int span=0;for(int e:star.k)span=max(span,int(bit_width(unsigned(e))));
                            for(int h:verts(unused)){if(h>=span&&padded)continue;if(h>=span)padded=true;
                                maplet[j]=h;go(go,todo^b,unused^(1<<h));maplet[j]=-1;}
                            return;}
                    int partners=near[y]|((core>>y&1)?(core&~(1<<y)):0);
                    for(int z:verts(partners)){''')
rep('int known=near[y]&near[z],atZ=maplet[z];', '''int known=near[y]&near[z],atZ=maplet[z];
                        if((core>>y&1)&&(core>>z&1))known|=core&~((1<<y)|(1<<z));''')
rep('                    unique.insert(value);','''                    unique.insert(value);
                    };int unused=((1<<(V-1))-1)&~(target|(1<<role.x));extendCore(extendCore,extra,unused);''')
rep('for(int y=0;y<span;y++)for(int z:verts(near[y]))','for(int y=0;y<span;y++)for(int z:verts(near[y]|((core>>y&1)?(core&~(1<<y)):0)))')
src=here/'core8.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
    src.write_text(orig);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True);raise SystemExit
v,mode=map(int,sys.argv[1:3]);inputfile=Path(sys.argv[3]);tag=sys.argv[4]
rootfile=here.parents[1]/'frontier20261120_push/next/all_links.txt'
K=[list(map(int,l.split()[1:]))for l in rootfile.open()if l.startswith('8 ')]
slots=[int(l.split()[0]) for l in inputfile.open() if int(l.split()[1])!=0]
for i in slots:
    k=K[i];span=max(k).bit_length()
    n=[set(z for z in range(span) if z!=y and any(e>>z&1 and e>>y&1 for e in k))for y in range(span)]
    options=[]
    for L in (4,5,6,7):
        for s in itertools.combinations(range(span),L):
            misses=[len(set(s)-{y}-n[y]) for y in s]
            if max(misses)>2:continue
            # Use full Pasch or compact stars first, then cores exposing two unknown labels.
            options.append((max(misses),sum(misses),-len(s),sum(1<<y for y in s)))
    options.sort()
    path=here/f'core_single_{v}_{tag}.txt';out=here/f'core_work_{v}_{tag}.out'
    path.write_text(f'{i} 1\n');count=0;closed=False
    for _,_,_,m in options[:40]:
        count+=1
        subprocess.run([exe,str(v),str(mode),rootfile.parent/'tokens.txt',rootfile,here/'cells15_peakcap4.bin',path,out],stdout=subprocess.DEVNULL,check=True,env=dict(os.environ,SUNFLOWER_SATELLITE_CORE=str(m)))
        sid,yes,nodes=map(int,out.read_text().split());assert sid==i
        if yes==0:
            print('root',i,'closed by named sites mask',m,'cores tested',count,flush=True);closed=True;break
    if not closed:print('root',i,'remaining after',count,'cores',flush=True)
