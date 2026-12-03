"""Validate the 66 complementary pairs and join their results to the 637 complete split pairs."""
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
H=Path(__file__).resolve().parent
EX=(0,1,28,29,30,31,32,33,34,35,36)
def read(paths,mode):
    for f in paths:
        if f.exists() and f.stat().st_size:
            data=f.read_text().splitlines();s=data[-1].split()
            if s[0]==mode:return s
def evaluate(a,b):
    d=H/'partial'/f'mobile_{b}';extra=H/'partial_models'/f'{a}_{b}';paths=(d/f'primary_{a}.log',d/f'priority_{a}.log',extra/'uncut.log')
    p=read(paths,'primary');r=read((d/f'secondary_{a}.log',d/f'priority_secondary_{a}.log'),'secondary')
    if not p or not r:return
    assert p[1:10]==r[1:10];assert (p[-1]=='0')==(int(p[9])<1000)
    cap=int(p[9]);num=int(p[-3])
    if not num:assert cap<23;return ('elementary',a,b,cap,int(p[5]))
    log=extra/'price_replay.log'
    if not (log.exists() and log.stat().st_size):return
    s=log.read_text().splitlines()[-1].split()
    if s[0]!=f'{a}_{b}':return
    assert int(s[8])==num==int(s[10]) and s[12]=='0'
    # The full raw edge/trace intervals agree with the independent statistics and all reduced-board headers.
    raw=(extra/'uncut.log').read_text().splitlines();assert len(raw)==num+1 and raw[-1].split()[:12]==p[:12]
    shared=(extra/'shared').read_text();assert not shared.strip()
    ix=list(map(int,(extra/'board_numbers').read_text().split()))
    assert [(ix[int(v[1])],int(v[2]),int(v[3]),int(v[4])-32) for row in (extra/'results.log').read_text().splitlines()[:-1] for v in [row.split()]]==[tuple(map(int,z.split()[1:])) for z in raw[:-1]]
    return ('integer',a,b,cap,num)
def main(strict=False):
    st=Counter();missing=[]
    print('previous 637', (H/'637_pairs.log').read_text().splitlines()[0])
    for a,b in combinations_with_replacement(EX,2):
        if a==b==36:
            assert (H/'twins/replay_36_36_0.log').read_text().strip()=="verified 36_36_0 {'charts': 53901} maximum elementary total 46"
            print(a,b,'exact twin charts',53901,46);st['twins']+=1;continue
        results=[x for u,v in sorted({(a,b),(b,a)}) if (x:=evaluate(u,v))]
        if not results:missing.append((a,b));continue
        x=min(results);print(a,b,*x);st[x[0]]+=1
    print('resolved',dict(st),'missing',missing)
    if strict:
        assert not missing and sum(st.values())==66
        print('At order at least 55, any two degree-sixteen points occur together in a member.')
if __name__=='__main__':
    import sys;main('--full' in sys.argv)
