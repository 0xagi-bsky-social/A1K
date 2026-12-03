"""Exact maximum-pair codegree slices at order 55 on 17 sites, using the 521 edge bound."""
from pathlib import Path
from collections import Counter
from itertools import permutations
import hashlib,os,re,struct,subprocess,sys
from search import here,raw,src,prev,change,sequence
def build():
    fb=here.parent/'colored14/cells17.bin';bank=set()
    for c in struct.iter_unpack('16B',fb.read_bytes()):
        assert c[0]<=19
        d=[sum(c[m] for m in range(16)if m&(1<<i)) for i in range(4)]
        if max(d)!=14:continue
        def pair(i,j):
            mask=(1<<i)|(1<<j);return sum(c[m] for m in range(16) if m&mask==mask)
        if any(d[i]+d[j]<max(19,16+pair(i,j)) or d[i]==d[j]==14 and pair(i,j)>4 for i in range(4) for j in range(i)):continue
        for x in range(4):
            if d[x]!=14:continue
            for order in permutations(i for i in range(4) if i!=x):
                tags=[c[(1<<x)|(1<<y)]+4*c[15^(1<<y)] for y in order]
                ext=[c[sum(((m>>k)&1)<<y for k,y in enumerate(order))] for m in range(8)]
                bank.add(tuple(tags+ext))
    table=here/'anchor521.txt';table.write_text(''.join(' '.join(map(str,v))+'\n' for v in sorted(bank)))
    source=(here/'cohigh17.cpp').read_text().replace('edges=min(edges,544)','edges=min(edges,521)').replace('anchor17.txt','anchor521.txt')
    assert 'edges=min(edges,521)' in source
    f=here/'cap521.cpp';f.write_text(source)
    flags=(here/'cohigh17.flags').read_text().split()+['MATE_CAP=19']
    assert not {'TRACK_SHORE_PRICES','LOCAL_SHORE12'}&set(flags)
    subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+v for v in flags],f,'-o',here/'cap521'],check=True)
    print('compatible vertex projections',len(bank),flush=True)
def run(c):
    v=17;board=prev/'board17_general';extra=board/'extended_tables'
    exe=here/'cap521'
    files=[exe,here/'anchor521.txt',*(board/f for f in ('pairwide_links.txt','all_two_marks17.txt','roles_two_marks17.txt','reciprocal_14.txt','reciprocal_14_graphs.txt','edge_scores.txt')),*(extra/f for f in ('reciprocal_14_corners.txt','reciprocal_14_weights.txt'))]
    key=hashlib.sha256(b''.join(hashlib.sha256(f.read_bytes()).digest()for f in files)).hexdigest()
    roots=[list(map(int,l.split()[1:]))for l in files[2].open()if l.startswith('14 ')]
    out=here/f'cap521_marks{c}';out.mkdir(exist_ok=True)
    tally=Counter()
    def terminal(file,pattern):
        if not file.exists():return False
        lines=file.read_text().splitlines();return bool(lines and re.fullmatch(pattern,lines[-1]))
    for i in sequence(17):
        K=roots[i];marks=[j for j in range(max(K).bit_length())if sum(e>>j&1 for e in K)==c]
        fmt=r'result 55 14 %d {mark} threshold 1 alignments \d+ pruned \d+ leaves \d+ colored \d+ open 0 peak pool \d+'%i
        if any(terminal(f,fmt.format(mark=-1)) for folder in ['cohigh17_results','degree19_pair_results'] for f in (here/folder).glob(f'{i}_*.out')):
            tally['full root']+=len(marks);continue
        for j in marks:
            dest=out/f'{i}_{j}_{key[:16]}.out';pattern=fmt.format(mark=j)
            if not terminal(dest,pattern):
                with dest.open('w')as result:subprocess.run([exe,'55','14',str(i),str(j)],stdout=result,cwd=board,env=dict(os.environ,SUN18_MINIMUM_LOWER='9',SUN18_MINIMUM_UPPER='12'),check=True)
            assert terminal(dest,pattern);tally['marked']+=1
        if marks:print('root',i,'marks',len(marks),'cumulative',dict(tally),flush=True)
    print('complete grade',c,'total',sum(tally.values()),dict(tally),'hash',key,flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:run(int(sys.argv[1]))
