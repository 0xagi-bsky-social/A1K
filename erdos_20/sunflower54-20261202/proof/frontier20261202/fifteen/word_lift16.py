"""Align the labeled seven-neighbor words against the physical sixteen and seven stars."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';exe=p/'word_lift16'
if sys.argv[1]=='build':
 s=(p/'low_lift16.cpp').read_text();at=s.index('vector<array<int,9>> pr;');s=s[:at]+'''map<T,vector<Vec>> words;{ifstream in("'''+str(p/'word16_cases.txt')+'''");assert(in);for(string l;getline(in,l);){istringstream f(l);T key;for(int& x:key)f>>x;Vec v;int z;while(f>>z)v.push_back(z);words[key].push_back(move(v));}}
array<unordered_map<U,Scores>,64> byWord;{ifstream in("'''+str(p/'word_marks16.txt')+'''");assert(in);while(in>>k>>sig>>d>>w>>b1>>b2){assert(k>0&&k<64);auto& sc=byWord[k][sig];for(int j=0;j<int(modes.size());j++){auto [a,b,c]=modes[j];sc.px[d-7][j]=max(sc.px[d-7][j],1+a*w+b*b1+c*b2);}}}
'''+s[at:];s=s.replace('int src=0;Vec input;', 'auto itWords=words.find({id,si,u});if(itWords==words.end())continue;int src=0;Vec input;')
 s=s.replace('array<const Scores*,18> s{};', 'array<U,18> keyed{};array<const Scores*,18> s{};').replace('auto it=keys.find(ThirdStars::key(A[x],B[x],common[x]));','keyed[x]=ThirdStars::key(A[x],B[x],common[x]);auto it=keys.find(keyed[x]);')
 a=s.index('int targetW=');b=s.index('};recurse(recurse',a);outer=s[a:b].replace('stats[4]++;','').replace('stats[5]++;open','return true;}; if(!realizes())continue;stats[5]++;open').replace('return;', 'return false;');outer=outer.replace("open<<'\\n';", "open<<'\\n';break;}")
 s=s[:a]+'''for(auto& pattern:itWords->second){bool compatible=true;assert(int(pattern.size())==P.span);for(int a=0;a<P.span;a++)if(a!=u){int x=countr_zero(unsigned(image[a]));auto it=byWord[pattern[a]].find(keyed[x]);if(it==byWord[pattern[a]].end()){compatible=false;break;}s[x]=&it->second;}
if(!compatible)continue;stats[4]++;auto realizes=[&]()->bool{
'''+outer+s[b:];f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native','-I'+str(base),'-I'+str(six),str(f),'-o',str(exe)],check=True)
else:
 ids=list(map(int,sys.argv[1:]))if sys.argv[1]!='all'else list(map(int,(p/'low_lift16_wanted.txt').read_text().split()));label='all'if sys.argv[1]=='all'else '_'.join(map(str,ids));wanted=p/f'word_lift16_{label}.in';wanted.write_text(''.join(f'{i}\n'for i in ids));subprocess.run([exe,base/'all_links.txt',six/'roles55.txt',six/'seven_sorted_prices.txt',six/'seven_tail_32.txt',wanted,p/f'word_lift16_{label}.counts',p/f'word_lift16_{label}.live'],check=True)
