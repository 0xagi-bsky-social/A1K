"""Replay the numerical contradiction using an independent complete high-link census and dual arithmetic."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import json
from collections import Counter
from fractions import Fraction
import fullstars56
import flag56
H=Path(__file__).resolve().parent
def independent_input():
    P=H.parent
    def lines():
        yield "1 7"
        for d in range(2,17):
            f=P/'density'/f'all_low_{d}.txt' if d<=9 else P/'next/rank3'/f'eligible_{d}.txt'
            for row in f.read_text().splitlines():yield str(d)+' '+row
    return '\n'.join(lines())+'\n'
def math_cost(model,proof):
    n,B,Hull=model;prices,signed=proof;reduced=[0]*n;total=0
    for j,a in prices:
        assert isinstance(a,int) and a>=0
        weights,b=B[j];total+=a*b
        for k,v in weights:reduced[k]+=a*v
    for (rows,pts),p in zip(Hull,signed,strict=True):
        price=dict(p);assert len(p)==len(price)
        total+=max(sum(price.get(j,0)*v for j,v in row) for row in pts)
        for j,a in p:
            for k,v in rows[j]:reduced[k]+=a*v
    return -total+sum(min(0,v) for v in reduced)
def main():
    fullstars56.input_data=independent_input
    with TemporaryDirectory() as tmp:
        tmp=Path(tmp);base=tmp/'base';flag=tmp/'flag'
        for src,exe in [('project56.cpp',base),('flag_project.cpp',flag)]:run(['g++','-std=c++20','-O3',str(H/src),'-o',str(exe)],check=True)
        rec=json.loads((H/'flagz0side-56-20-j0-b-1-m0.json').read_text());m,meta=flag56.build(20,56,base,flag,zero=(0,),sideblocks=True)
        assert json.loads(json.dumps(meta))==rec['meta'];gap=math_cost(m,rec['cert']);assert gap==rec['margin']>0
        print('N56 completely unrestricted single 20-root; exactly recomputed separator',gap,'variables',m[0],'base',len(m[1]),'finite pattern blocks',list(map(lambda p:len(p[1]),m[2])),flush=True)
if __name__=='__main__':main()
