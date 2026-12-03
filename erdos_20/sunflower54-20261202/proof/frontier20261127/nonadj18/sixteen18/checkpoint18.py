"""Compare the unrestricted 18/16 proof and all four finite certificates stages."""
from pathlib import Path
import ast,sys
from collections import Counter
H=Path(__file__).resolve().parent
def main(full=False):
    physical={}
    for line in (H/'chart_replay.log').read_text().splitlines():
        physical[int(line.split()[2])]=Counter(ast.literal_eval(line.split('adjacent',1)[1].strip()))
    raw=Counter();checker=Counter()
    for a in range(37):
        d=H/f'point_{a}';labels={row.split()[0] for row in (d/'tasks.txt').read_text().splitlines()};seen=set()
        f=H/f'checked_{a}.log';rows=f.read_text().splitlines() if f.exists() else []
        initial={}
        for l in labels:
            s=(d/l/'results.log').read_text().splitlines()[-1].split()
            assert s[:2]==['summary',l] and int(s[13])==0
            initial[l]=tuple(int(s[i]) for i in (5,7,15,17))
            raw.update(dict(roles=1,boards=int(s[5]),layouts=int(s[7]),initial_exceptions=int(s[17])))
        for row in rows:
            s=row.split();l=s[0];assert l in labels-seen;seen.add(l)
            n,lay,peak,amount,simple,fractional=(int(s[i]) for i in (2,4,6,8,10,12))
            assert initial[l]==(n,lay,peak,amount) and amount==simple+fractional
            checker.update(dict(roles=1,boards=n,layouts=lay,initial_exceptions=amount,simple=simple,rational=fractional))
        if full:
            assert labels==seen and sum(z[0] for z in initial.values())==physical[a]['boards'] and len(labels)==physical[a]['roles']
    print('primary adjacent',dict(raw));print('independent adjacent',dict(checker))
    counts=[int(x) for x in (H/'multiverify_25_2.log').read_text().split()]
    line=(H/'batch_25_2.log').read_text().splitlines()[-1].split()
    assert [int(line[i]) for i in (2,3,5,7,9,11,15)]==counts and counts[-1]==20 and int(line[-1])==0
    assert (H/'deletions.log').read_text().splitlines()[-1].endswith('[(25, 2, 21)]')
    print('noncooccurring residual',(counts[2],counts[3],counts[4],counts[-1]))
    if full:
        for k in raw:assert raw[k]==checker[k]
        assert (H/'rational_replay.log').read_text().splitlines()[-1]==f"verified all {checker['rational']}"
        assert len(physical)==37
        print('Every degree-eighteen point at order 55 or greater has all other point degrees at most fifteen.')
if __name__=='__main__':main('--full' in sys.argv)
