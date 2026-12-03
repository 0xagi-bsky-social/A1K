"""Retain individual seven-link coordinates and their reciprocal incidence words at the surviving root."""
from pathlib import Path
import sys,subprocess
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';cells=p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin'
if sys.argv[1]=='build':
 s=(six/'seven_priced.cpp').read_text();old='V key{id,i,v};key.insert(key.end(),h.begin(),h.end());outcome[key]=max(outcome[key],score+w);';assert old in s;s=s.replace(old,'''if(i==32){V key{id,i,v,high,span};for(int a=0;a<span;a++){key.push_back(degree[a]);for(int t:state[a])if(t)key.push_back(t);key.push_back(0);}outcome[key]=max(outcome[key],score+w);}''');f=p/'seven_words16.cpp';f.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(f),'-o',str(f.with_suffix(''))],check=True)
else:subprocess.run([p/'seven_words16',base/'all_links.txt',cells,six/'seven_all_known.txt',p/'seven_words16.txt',six/'domain55.txt'],check=True)
