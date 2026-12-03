"""Reconstruct every admissible physical marked companion at a maximum-fourteen site."""
from pathlib import Path
import subprocess,sys
from search import here,raw,change
def build():
    source=(here.parent/'fifteen/role_domains17.cpp').read_text()
    start=source.index('        int n15=count');end=source.index('        bool ok=true;',start)
    source=source[:start]+'''        if(*min_element(D,D+4)<9||*max_element(D,D+4)!=14||c[0]>mode)continue;
'''+source[end:]
    source=source.replace('if(D[i]+D[j]<max(19,16+co))','if(D[i]+D[j]<max(19,16+co)||(D[i]==14&&D[j]==14&&co>4))')
    source=source.replace('D[x]!=15','D[x]!=14').replace('if(d==15)lowLinks','if(d==14)lowLinks')
    source=source.replace('d<=15','d<=14').replace('i<15;i++','i<14;i++').replace('rowOptions(15)','rowOptions(14)')
    source=source.replace('int lo=15+8*(V-1-span),hi=15+15*(V-1-span)','int lo=14+9*(V-1-span),hi=14+14*(V-1-span)')
    start=source.index('                const int limit=');end=source.index('                    auto& pool=active[miss];',start)
    source=source[:start]+'''                const int limit=14*V-220;
                for(int miss=0;miss<span;miss++){
                    array<int,64> dp,nxt;dp.fill(-1000000);dp[0]=0;
                    for(int y=0;y<V-1;y++)if(y!=miss){nxt.fill(-1000000);
                        for(int d=9;d<=14;d++)if(mx[y][d]>=0)for(int j=0;j+14-d<=limit;j++)if(dp[j]>=0)
                            nxt[j+14-d]=max(nxt[j+14-d],dp[j]+mx[y][d]);dp=nxt;}
                    for(int d=9;d<=14;d++){int other=dp[limit-14+d];
                        thresholds[m][miss][d]=aa*((mode==18?12540:12228)-weight(k))+bb*(14*6*(56-mode)-weight(k))-other;}
'''+source[end:]
    source=source.replace('charge[value]=front;', 'assert(!charge.count(value)||charge[value]==front);charge[value]=front;')
    source=source.replace(str(here.parent/'fifteen/marked_domains17_'),str(here/'role14_')+'"+to_string(mode)+"_')
    source=source.replace('int V=stoi(argv[1]),mode=stoi(argv[2]);','int V=stoi(argv[1]),mode=stoi(argv[2]);assert(V==17&&(mode==18||mode==19));')
    f=here/'marked_root.cpp';f.write_text(source)
    subprocess.run(['g++','-std=c++20','-O3','-march=native',f,'-o',here/'marked_root'],check=True)
def run(mode,ids):
    batch=here/f'role14_jobs{mode}.txt';batch.write_text(''.join(f'{i} 1\n'for i in ids))
    subprocess.run([here/'marked_root','17',str(mode),raw/'tokens.txt',raw/'all_links.txt',here.parent/'colored14/cells17.bin',batch,here/f'role14_trace{mode}.txt'],check=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    else:run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
