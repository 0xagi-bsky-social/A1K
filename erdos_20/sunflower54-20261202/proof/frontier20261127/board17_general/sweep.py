"""Checkpoint seventeen-site maximum-degree root exclusions at sizes 55 and 56."""
from pathlib import Path
from subprocess import run
import sys,json,os,hashlib
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'frontier20261120_push/next'))
from catalogue import physical
from maxroot_sweep import weight

def run_cases(exe,n,d,offset=0,step=1,reverse=0):
    tag={0:'',1:'r',2:'m'}[reverse]
    dest=HERE/f'cases_{n}_{d}_{offset}_{step}{tag}.jsonl'
    done={i for i,_ in map(json.loads,dest.open())} if dest.exists() else set()
    cases=list(enumerate(physical(d)))
    journal=os.environ.get('SUNFLOWER_KEEP_SEGMENTS')=='1'
    if journal:
        cap=16 if d>=19 or d>=17 and os.environ.get('SUNFLOWER_UNIQUE_HIGH')=='1' else d
        dependencies=[Path(exe),*(HERE/s for s in ('all_links.txt','pairwide_links.txt','role_score_low.txt','all_two_marks17.txt','roles_two_marks17.txt','edge_scores.txt')),
                      HERE/f'reciprocal_{cap}.txt',HERE/f'reciprocal_{cap}_graphs.txt',
                      HERE/f'extended_tables/reciprocal_{cap}_weights.txt',HERE/f'extended_tables/reciprocal_{cap}_corners.txt']
        if os.environ.get('SUNFLOWER_FOUR')=='1':dependencies.append(HERE/'four14_bank.txt')
        digest=hashlib.sha256(b''.join(hashlib.sha256(p.read_bytes()).digest() for p in dependencies)).hexdigest()
        (HERE/'segments').mkdir(exist_ok=True)
    if reverse==1:cases.reverse()
    if reverse==2:
        midpoint=len(cases)//2;cases.sort(key=lambda item:abs(item[0]-midpoint))
    for i,f in cases:
        if i in done or i%step!=offset or max(f).bit_length()>=17:continue
        if any(j==i for path in HERE.glob(f'cases_{n}_{d}_*_*.jsonl') for j,_ in map(json.loads,path.open())):continue
        env=None
        if journal:
            stamp=f'{digest} {n} {d} {i} -1';file=HERE/'segments'/f'{n}_{d}_{i}_{digest[:16]}.txt'
            if not file.exists():file.write_text(stamp+'\n')
            env=dict(os.environ,SUNFLOWER_SEGMENT_KEY=stamp,SUNFLOWER_SEGMENT_FILE=str(file))
        out=run([exe,str(n),str(d),str(i),'-1'],cwd=HERE,capture_output=True,text=True,env=env)
        if out.returncode:raise RuntimeError((n,d,i,out.returncode,out.stderr[-1800:]))
        lines=out.stdout.splitlines();fields=lines[-1].split();assert fields[:5]==['result',str(n),str(d),str(i),'-1']
        stats={fields[k]:int(fields[k+1]) for k in (5,7,9,11,13,15)}
        if stats['open']:(HERE/f'survivors_{n}_{d}_{i}.txt').write_text(out.stdout)
        with dest.open('a') as file:print(json.dumps([i,stats]),file=file)
        print(n,d,i,weight(f),stats,flush=True)

if __name__=='__main__':run_cases(sys.argv[1],*map(int,sys.argv[2:]))
