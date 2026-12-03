"""Continuous covering and point-link bounds using the intersecting outer triples."""
import json,sys
from hull_price import context,solve_lp,np
from quick_nineteen import generate
from exterior_triple_cliques import clique_masks,bits

def classes(ts,cs):
    tri,masks=clique_masks(ts);caps=[2]*len(ts)
    for I,b in cs:
        if len(I)==1:caps[I[0]]=min(caps[I[0]],b)
    table=np.zeros((len(masks),len(tri)),dtype=np.int32)
    for i,Q in enumerate(masks):
        for j in bits(Q):table[i,j]=caps[tri[j]]
    return tri,table

def run(k,indexes):
    for i in indexes:
        folder,H,ts,cs=context(i,7,k)
        goal=37-k
        for h in H:
            cs.append(([j for j,u in enumerate(ts) if (u&h).bit_count()>=2],
                       14-sum((a&h).bit_count()>=2 for a in H)))
        cs.append(([j for j,u in enumerate(ts) if u.bit_count()==3],20-k))
        table=classes(ts,cs)
        outcomes=[]
        for cut in (13,12,11):
            tabs=generate(i,cut,'/tmp/shore_group_surface',folder,H,ts)+[table]
            b,d,w,e,it=solve_lp(len(ts),cs,tabs,goal,downsets=(len(tabs)-1,))
            print(k,i,cut,len(table[1]),b/d,flush=True)
            outcomes.append([cut,b,d,w,e])
            (folder/f'{i}.triple_hull.json').write_text(json.dumps(outcomes)+'\n')
            if b<goal*d:break

if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
