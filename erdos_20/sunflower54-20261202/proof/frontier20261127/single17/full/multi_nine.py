"""First-order exterior prices for p-bearing secondary nine subfamilies."""
from first import H,build,solve
import json,sys
def run(a,checks):
    data=json.loads((H.parent/'near9/marked_centered9.json').read_text())[str(a)]
    only=[int(arg[7:]) for arg in sys.argv if arg.startswith("--only=")]
    for j,(marks,keys) in enumerate(data):
        if only and j not in only:continue
        C,A,B,d=build(a,'empty',0,55,multi=marks)
        assert d==38-len(marks)
        options='_'.join(x[2:] for x in sys.argv if x.startswith('--') and x!='--check' and not x.startswith('--only='))
        path=H/f'centered9_{a}_{j}_{options}.json'
        num,den=solve(A,C,B,path,d,checks,[] if not checks else None)
        print('nine',a,j,'fixed marks',len(marks),'geometry',len(keys),'price',num,den,'need',d,flush=True)
if __name__=='__main__':
    for a in map(int,(x for x in sys.argv[1:] if not x.startswith('--'))):run(a,'--check' in sys.argv)
