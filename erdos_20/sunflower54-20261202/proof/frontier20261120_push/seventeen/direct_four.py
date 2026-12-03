"""Enumerate every literal corner-zero completion, with no point-link catalogue or stabilizer search."""
from max18_roots import *
from collections import defaultdict
from itertools import permutations
def key(extras,col):
    # Encode actual site columns under permutations of the at most three new rows.
    labels=tuple(col)+(0,)*(13-len(col))
    return min(tuple(sorted((q,sum((r>>(i+4)&1)<<j for j,r in enumerate(order))) for i,q in enumerate(labels))) for order in permutations(extras))
def main():
    inputs=root_list();totals=[]
    with TemporaryDirectory() as temp:
        tmp=Path(temp);exe=tmp/'scan';libs=compile_libs(tmp)
        run(['c++','-std=c++20','-O3',P/'direct_four.cpp','-o',exe],check=True)
        for k,entry in map(json.loads,(P/'max18_matrix_all.jsonl').open()):
            if entry!=['open']:continue
            i,j,h,e,d,col=inputs[k];fixed=realize(h,e,col)
            proof=json.loads((P/f'max18_four_{k}.json').read_text());pt=proof['corner']
            out=run([exe],input=' '.join(map(str,[k,d[pt],len(fixed),pt,*fixed]))+'\n',text=True,capture_output=True,check=True)
            counts=Counter()
            for l in out.stdout.splitlines():
                q,*s=map(int,l.split());assert q==k;counts[key(s,col)]+=1
            record={}
            for _,s,leaf in proof['leaves']:
                assert leaf[0]=='price'
                mat,b,u=reconstruct(libs[0],d,fixed+tuple(s),board=17,dis_limit=18,shore=True)
                assert check_price(mat,b,u,leaf[1]);record[key(s,col)]=leaf[0]
            assert counts.keys()==record.keys()
            totals.append((k,sum(counts.values()),len(counts)))
    print('all labeled completions (mark, count, orbits with verified strict price)',totals,flush=True)
if __name__=='__main__':main()
