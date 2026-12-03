"""Complete local stars about two marked rows with variable-size common graphs and latent same-side labels."""
from pathlib import Path
from itertools import combinations
import sys,subprocess
H=Path(__file__).resolve().parent;TOP=H.parent;M=TOP/'marked';sys.path.insert(0,str(M))
import templates as core
from external_nine import expand,vertices,bit
from domains import autos
from supports import shape
def sides(idx):
    names=('10','8b' if idx==2 else 'q')
    return tuple(tuple(sorted(bit(z) for z in shape[n])) for n in names)
def side_options(f):
    G=autos(f);todo={bit(z) for z in combinations(vertices(f),4)};out=[]
    while todo:
        u=min(todo);todo-={expand(u,g) for g in G};out.append(u)
    return out
def specification(f,own,q):
    edges0=[r^(1<<q) for r in f if r>>q&1];labs=vertices(edges0);near=bit(labs)
    edges=tuple(sorted(bit(j for j,v in enumerate(labs) if r>>v&1) for r in edges0))
    pick=bit(j for j,v in enumerate(labs) if own>>v&1)
    if own>>q&1:
        mode='full' if not((own^(1<<q))&~near) else 'partial'
    else:mode='hit' if not(own&~near) else 'free'
    key='_'.join(map(str,edges))+f'__{pick}__{mode}'
    return key,edges,pick,labs,mode
def role(f,own,q):return specification(f,own,q)[:4]
def generate(types):
    s=(M/'marked_cover.cpp').read_text().replace('if(argc<2)','if(argc<3)')
    a='U chosen=stoul(argv[1]);bool required=popcount(chosen)==3;for(int i=2;i<argc;i++)'
    b='U chosen=stoul(argv[1]);string mode=argv[2];bool required=mode=="full";for(int i=3;i<argc;i++)'
    assert a in s;s=s.replace(a,b)
    s=s.replace('(required||all_of(other.begin(),other.end(),','(mode!="hit"||all_of(other.begin(),other.end(),')
    p=H/'general_marked.cpp';p.write_text(s);exe='/tmp/sf18_partly_named';subprocess.run(['g++','-std=c++20','-O3',p,'-o',exe],check=True)
    done=set();history=set()
    for path in H.glob('templates*.log'):
        for line in path.read_text().splitlines():
            words=line.split()
            if len(words)>4 and words[0]=='reuse':history.add(words[4])
            elif len(words)>4 and words[0].isdigit() and words[4]=='rooted':history.add(words[3])
    for idx in types:
        for f in sides(idx):
            for own in side_options(f):
                for q in vertices(f):
                    key,e,k,labs,mode=specification(f,own,q)
                    if key in done:continue
                    done.add(key);dest=H/(key+'.txt');ref=M/('_'.join(map(str,e))+f'__{k}.txt')
                    if key in history and dest.exists() and dest.stat().st_size:continue
                    common=TOP/'one_mark'/('_'.join(map(str,e))+'.txt')
                    generation=TOP/'one_mark/enumerated.txt'
                    if mode in ('partial','free') and generation.exists() and '_'.join(map(str,e)) in {z.split()[1] for z in generation.read_text().splitlines()}:
                        if not dest.exists():dest.symlink_to(common)
                        elif not dest.samefile(common):
                            import filecmp
                            if not filecmp.cmp(dest,common,shallow=False):
                                assert key not in history
                                dest.replace(dest.with_suffix('.interrupted'));dest.symlink_to(common)
                        print('reuse',idx,own,q,key,flush=True);continue
                    if mode in ('hit','full') and ref.exists() and ref.stat().st_size:
                        if not dest.exists():dest.symlink_to(ref)
                        print('reuse',idx,own,q,key,flush=True);continue
                    with (TOP/'complete_through15.txt').open() as inp,dest.open('w') as out:z=subprocess.run([exe,str(k),mode,*map(str,e)],stdin=inp,stdout=out,stderr=subprocess.PIPE,text=True,check=True)
                    print(idx,own,q,key,z.stderr.strip(),flush=True)
if __name__=='__main__':generate(list(map(int,sys.argv[1:])))
