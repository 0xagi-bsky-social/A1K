"""Check a complete second route through the unmarked nine- and ten-link domains."""
from pathlib import Path
from replay_max_shore import indices
from check_maxeight import parse
from shore_coverage import receipt
ROOT=Path(__file__).resolve().parent

def ten():
    expected=indices(10,18)
    first={}
    for line in (ROOT/'max10_cap.log').read_text().splitlines():
        k,i,p,size,n,node,prefix,pc,comp,nc,live,rest,budget,cut=line.split()
        assert (k,p,n,prefix,comp,live,budget)==('10','pool','nodes','prefix','complete','live','budget')
        i=int(i);assert i not in first
        first[i]=(int(node),int(rest),int(cut))
    assert first.keys()==expected
    left={i for i,(_,r,c) in first.items() if r or c}
    assert left=={11461}
    tail=parse((ROOT/'independent_cap_tail.log').read_text())
    assert tail.keys()==left and all(cut==n==0 for _,_,cut,n in tail.values())
    print('maximum 10, unrestricted inputs',len(expected),'first pass complete',len(expected)-len(left),
          'first nodes',sum(n for n,_,_ in first.values()),'last model',sorted(left),
          'last nodes',sum(n for _,n,_,_ in tail.values()),'open 0')

if __name__=='__main__':
    assert receipt('ambient18-9')==12967 and receipt('ambient18-10')==11388
    nine=parse((ROOT/'unmarked_fresh_9.log').read_text())
    assert nine.keys()==indices(9,18) and all(cut==n==0 for _,_,cut,n in nine.values())
    print('maximum 9, unrestricted inputs',len(nine),'single fresh pass nodes',sum(n for _,n,_,_ in nine.values()),'open 0')
    ten()
