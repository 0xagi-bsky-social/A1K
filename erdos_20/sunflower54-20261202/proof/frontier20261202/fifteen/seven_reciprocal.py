"""Enumerate complete, consistent marked words at a seven-site with the N-48 corner bound."""
import inspect,json,sys
from pathlib import Path
p=Path(__file__).resolve().parent
q=p.parents[1]/'frontier20261127'/'low4'
sys.path.insert(0,str(q))
import reciprocal_small as rs
raw=inspect.getsource(rs.run)
raw=raw.replace('        u=sorted', '        u=sorted')
raw=raw.replace('        if h==59 and sum(U[i]', '        if small==7 and sum(U[i] for i in q if D[i]!=small)+2*g>59:continue\n        if h==59 and sum(U[i]')
# Full containment in a possible role is equivalent to prefix membership in the downward closure.
start=raw.index('    from functools import lru_cache')
end=raw.index('    live=[]',start)
raw=raw[:start]+'''    from itertools import combinations
    prefixes=set()
    for degree,word in donors:
        for i in range(1,len(word)+1):
            for subset in combinations(word,i):prefixes.add((degree,len(word),subset))
    def starts(degree,c,slots):return (degree,c,slots) in prefixes
'''+raw[end:]
raw=raw.replace('        if not all(tables):continue', '        if not all(tables):continue\n        print("row feasible",idx,[len(t)for t in tables],flush=True)')
raw=raw.replace('        if states:\n            live.append(idx)', '''        if states:
            print('complete colorings',idx,len(states),flush=True)
            for state in sorted(states):
                writer.write(json.dumps([idx,state],separators=(',',':'))+'\\n')
            writer.flush()
            live.append(idx)''')
with (p/'seven_port_states.jsonl').open('w') as writer:
    space=dict(rs.__dict__,writer=writer,json=json);exec(raw,space)
    space['run'](55,15,7,60,1)
