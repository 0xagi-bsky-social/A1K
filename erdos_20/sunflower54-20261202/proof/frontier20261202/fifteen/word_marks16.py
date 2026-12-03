"""Index all physical two-mark bounds by the complete reciprocal word on the low neighbor."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';exe=p/'word_marks16'
if sys.argv[1]=='build':
 s=(six/'marks18.cpp').read_text().replace('if(argc!=3)','if(argc!=4)').replace('    map<array<unsigned long long,3>,vector<Triple>> table;', '''    map<vector<int>,int> codes;{ifstream f(argv[3]);assert(f);int id,n;while(f>>id>>n){vector<int> z(n);for(int& q:z)f>>q;codes[z]=id;}}
    map<array<unsigned long long,3>,vector<Triple>> table;''')
 a=s.index('        ++nmodel;');s=s[:a]+'''        array<int,V> ids{};for(int q=0;q<span;q++){vector<int> ports;for(int r:rows)if(r>>q&1){array<int,3>a{};int i=0,mark=0;for(int x:verts(r)){int t=0;for(int h:rows)if(h!=r){t+=int((h&r)==(1<<x))+4*int((h&r)==(r^(1<<x)));}a[i++]=t;if(x==q)mark=t;}sort(a.begin(),a.end());int t=d;for(int j:a)t=t*8+j;ports.push_back(8*t+mark);}sort(ports.begin(),ports.end());auto it=codes.find(ports);if(it!=codes.end())ids[q]=it->second;}
'''+s[a:]
 s=s.replace('if(u!=v){','if(u!=v&&ids[v]){').replace('add(table[{0,ThirdStars::key(a,b,c),unsigned(d)}],val);','add(table[{unsigned(ids[v]),ThirdStars::key(a,b,c),unsigned(d)}],val);').replace('add(table[{1,ThirdStars::partial(a,b,c,c),unsigned(d)}],val);','')
 f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-O3','-std=c++20','-I'+str(base),str(f),'-o',str(exe)],check=True)
else:subprocess.run([exe,base/'all_links.txt',p/'word_marks16.txt',p/'word16_dictionary.txt'],check=True)
