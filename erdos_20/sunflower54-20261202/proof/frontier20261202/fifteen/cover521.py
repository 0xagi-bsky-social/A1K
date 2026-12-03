"""Recompute rootwise compulsory partner sets with mutually nonadjacent peaks and E at most 521."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next';s=(p/'role_cover.cpp').read_text()
s=s.replace('minD=V==17?6:7','minD=9').replace('if(!ok)continue;','if(!ok||c[0]>19||count(d.begin(),d.end(),15)>1)continue;')
s=s.replace('needW=11952,needRole=6*(56-20)*15','needW=12228,needRole=6*(56-19)*15')
s=s.replace('Domain dom=initial;for(int i=0;i<V-1;i++)if(m>>i&1)', 'Domain dom=initial;for(int j=0;j<V-1;j++)if(mult[j])dom[j]&=~(1<<9);for(int i=0;i<V-1;i++)if(m>>i&1)')
a='        int best=0;for(int e=12;e<=15;e++)'
s=s.replace(a,'''        for(int i=0;i<V-1;i++)if(mult[i]>=3)for(int j=0;j<i;j++)if(mult[j]>=3)for(int t=0;t<j;t++)if(mult[t]>=3)choices.insert((1<<i)|(1<<j)|(1<<t));
        for(int m=1;m<=6;m++){int mask=0;for(int j=0;j<V-1;j++)if(mult[j]>=m)mask|=1<<j;
            if(mask)for(int i=0;i<V-1;i++)if(mult[i])choices.insert(mask|(1<<i));}
'''+a)
f=p/'cover521.cpp';prog=f.with_suffix('');f.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(f),'-o',str(prog)],check=True)
subprocess.run([prog,'17',p.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin',q/'all_links.txt',p/'cover521.txt'],check=True)
