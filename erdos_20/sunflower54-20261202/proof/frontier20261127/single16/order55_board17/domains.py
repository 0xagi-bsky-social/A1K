"""Physical rooted row words and possible positions of the unique sixteen on the 55/17 board."""
from collections import defaultdict
from pathlib import Path
import subprocess
import sys

from build import here,front,old,compile,repl

def row_words():
    s=(front/'single16/delete_rows.cpp').read_text()
    s=repl(s,'assert(argc==8);','assert(argc==8);')
    begin=s.index('        int minCount=');end=s.index('        Row sorted=',begin)
    s=s[:begin]+'''        bool good=true;
        std::array<int,4> ds;for(int i=0;i<4;i++)ds[i]=all[row[i]][0];
        for(int i=0;i<4;i++){
            int other=2*c[0];for(int j=0;j<4;j++)if(i!=j)other+=c[1<<j];
            if(other>(ds[i]<=7?59:60))good=false;
            for(int j=0;j<i;j++)if(ds[i]+ds[j]<18)good=false;
        }
        if(!good)continue;
'''+s[end:]
    p=here/'words55.cpp';p.write_text(s);compile(p,[])
    src=front/'triple_moments/cells_55_16_18.bin'
    subprocess.run([p.with_suffix(''),old/'tokens.txt',src,'/dev/null','/dev/null',
                    here/'anchor55.txt','/dev/null',here/'degree55.txt'],check=True)

def domains():
    s=(here.parent/'reciprocal18/locations.cpp').read_text()
    s=s.replace('Dom=array<int,17>','Dom=array<int,16>').replace('s<19?0:min(6,s-17)','s<18?0:min(6,s-16)')
    s=s.replace('d<8||d>15','d<6||d>15').replace('b.end())<8','b.end())<6').replace('b[j]-8','b[j]-6')
    s=s.replace('span>17','span>16').replace('min(17,span+1)','min(16,span+1)').replace('k<17','k<16').replace('j<17','j<16').replace('v=8;','v=6;').replace('1<<(v-8)','1<<(v-6)')
    s=repl(s,'goal=224-d-8*17','goal=220-d-6*16')
    s=repl(s,'int fifteens=0;for(int m:c)fifteens+=m==(1<<7);if(fifteens+(d==15)>7)return false;','')
    s=s.replace('for(d=8;','for(d=6;')
    p=here/'locations55.cpp';p.write_text(s);compile(p,[])
    subprocess.run([p.with_suffix(''),old/'all_links.txt',here/'degree55.txt','/dev/null',here/'donors55.txt'],check=True)
    marks=defaultdict(int);indices=defaultdict(int)
    for line in (here/'donors55.txt').open():
        d,i,v,b=map(int,line.split());marks[d,i]|=1<<v
    with (here/'domain55.txt').open('w') as f:
        for line in (old/'all_links.txt').open():
            d,*K=map(int,line.split())
            if 6<=d<=15:
                print(d,marks[d,indices[d]],*sorted(K),file=f);indices[d]+=1

def check():
    s=(here.parent/'reciprocal18/verify_domain.cpp').read_text()
    s=s.replace('array<unsigned,17>','array<unsigned,16>').replace('array<int,17>','array<int,16>')
    s=s.replace('d<8||d>15','d<6||d>15').replace('ds.end())<8','ds.end())<6').replace('int g=8','int g=6')
    s=s.replace('int v=8','int v=6').replace('224-degree','220-degree').replace('||forced>7','').replace('&&!(forced==7&&v==15&&dom[i]!=bit)','')
    s=s.replace('i<17','i<16').replace('s<17','s<16').replace('n+1,17','n+1,16').replace('d+g<19?0:min(6,d+g-17)','d+g<18?0:min(6,d+g-16)')
    s=repl(s,'int n=bit_width(unsigned(un));vector<A>', 'int n=bit_width(unsigned(un));if(n>16){assert(!allowed);continue;}vector<A>')
    p=here/'verify_domains55.cpp';p.write_text(s);compile(p,[])
    subprocess.run([p.with_suffix(''),here/'domain55.txt',here/'degree55.txt'],check=True)

if __name__=='__main__':
    for a in sys.argv[1:]:{'rows':row_words,'domains':domains,'check':check}[a]()
