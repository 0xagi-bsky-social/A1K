"""For each ordinary q, split its p-bearing rows by their known blocker components."""
from collections import Counter

def components(n,edges):
    parts=[{i} for i in range(n)]
    for i,j in edges:
        a=next(s for s in parts if i in s);b=next(s for s in parts if j in s)
        if a is not b:a.update(b);parts.remove(b)
    return parts

def add(root,Y,baseof,toref,canon,fw,sc,G,im,cut,robust=False):
    todo=set(range(max(root).bit_length()));tally=Counter()
    while todo:
        q=min(todo);todo-={g[q] for g in G};Q=1<<q
        bearing=[f^Q for f in root if f&Q]
        others=[f for f in root if not f&Q];near=[r for r in Y if r&Q];far=[u for u in Y if not u&Q]
        assert 1<=len(bearing)<=6
        edges=[(i,j) for i,a in enumerate(bearing) for j,b in enumerate(bearing[:i])
               if any((a&b)==(a&f)==(b&f) for f in others)]
        for group in components(len(bearing),edges):
            row=Counter()
            for r in near:
                R=baseof[r];inv=toref[r]
                for u in far:
                    if not any((bearing[i]&r)==(bearing[i]&u)==(r&u) for i in group):continue
                    e=fw.get((R,canon[R][im(u,inv)],0))
                    if e is not None:row[e]-=sc[e]
            cut(row,-2 if robust else -1);tally['known components']+=1
        tally['ordinary site orbits']+=1
    return dict(tally)
