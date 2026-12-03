"""Both anchors have degree one in the other Q8 link. Fix the two hubs of their unique common edge."""
from supports import colors,size,shape,P
from itertools import product
def sorted_words(n):return [w for w in product(range(3),repeat=n) if tuple(sorted(w))==w]
with (P/'leaf_boards.txt').open('w') as f:
    for middle,leaf,far in product(sorted_words(3),range(3),colors('10')):
        colors_l=middle+(leaf,)+tuple(far)
        near=[2+i for i,c in enumerate(colors_l) if c==1]
        far=[2+i for i,c in enumerate(colors_l) if c==2]
        if len(near)>4 or len(far)>6:continue
        nxt=12
        while len(near)<4:near.append(nxt);nxt+=1
        while len(far)<6:far.append(nxt);nxt+=1
        print(nxt,*near,*far,file=f)
