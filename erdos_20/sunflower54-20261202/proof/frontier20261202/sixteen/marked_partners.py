"""Recover all full partners permitted jointly by the sixteen star rows on eighteen sites."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;base=p.parents[1]/'frontier20261120_push/next';cells=p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin'
def build():
 s=(p.parent/'fifteen/role_domains17.cpp').read_text()
 a=s.index('        int n15=count');b=s.index('        bool ok=true;',a);s=s[:a]+'''        if(*min_element(D,D+4)<7||count(D,D+4,16)!=1||c[0]>19)continue;
'''+s[b:]
 s=s.replace('int V=stoi(argv[1]),mode=stoi(argv[2]);','int V=stoi(argv[1]),mode=stoi(argv[2]);assert(V==18&&mode==19);')
 for a,b in [('D[x]!=15','D[x]!=16'),('if(h>60)','if(h>59)'),('if(d==15)lowLinks','if(d==16)lowLinks'),('if(d>=8&&d<=15','if(d>=7&&d<=15'),('if(d<9||d>14','if(d<7||d>15'),('d>=12?phys','d>=11?phys'),('using Option=array<int,49>','using Option=array<int,51>'),('array<int,15> typ','array<int,16> typ'),('array<T,15> face','array<T,16> face'),('rowOptions(15)','rowOptions(16)'),('i<15;i++','i<16;i++'),('[48]','[50]'),('[33+','[34+'),('[16+','[17+'),('int lo=15+8*(V-1-span),hi=15+15*(V-1-span)','int lo=16+7*(V-1-span),hi=16+15*(V-1-span)'),('for(int d=9;d<=15;d++)if(maxW','for(int d=7;d<=15;d++)if(maxW'),(str(base/'pairwide_links.txt'),str(base/'all_links.txt')),(str(p.parent/'fifteen/marked_domains17_'),str(p/'partners16_'))]:
  assert a in s,a;s=s.replace(a,b)
 a=s.index('                const int limit=');b=s.index('                    auto& pool=active[miss];',a)
 s=s[:a]+'''                const int limit=15*(V-1)-(220-16);
                for(int miss=0;miss<span;miss++){
                    array<int,64> dp,nxt;dp.fill(-1000000);dp[0]=0;
                    for(int y=0;y<V-1;y++)if(y!=miss){nxt.fill(-1000000);
                        for(int d=7;d<=15;d++)if(mx[y][d]>=0)for(int j=0;j+15-d<=limit;j++)if(dp[j]>=0)
                            nxt[j+15-d]=max(nxt[j+15-d],dp[j]+mx[y][d]);dp=nxt;}
                    for(int d=7;d<=15;d++){int other=dp[limit-15+d];thresholds[m][miss][d]=aa*(12228-weight(k))+bb*(3552-weight(k))-other;}
'''+s[b:]
 a='    vector<int> physicalId;';s=s.replace(a,'''    map<Vec,int> allowed;{ifstream f("'''+str(p/'domain55.txt')+'''");assert(f);int d,m;while(f>>d>>m){Vec k(d);for(auto& r:k)f>>r;allowed[k]=m;}}
    '''+a)
 s=s.replace('for(int x=0;x<span;x++){int g=shape(edges[x]);','for(int x=0;x<span;x++)if(allowed.at(sorted)>>x&1){int g=shape(edges[x]);')
 s=s.replace('charge[value]=front;', 'assert(!charge.count(value)||charge[value]==front);charge[value]=front;')
 s=s.replace('int id=highLinks.size();highLinks.push_back({k,d});auto sorted=k;sort(sorted.begin(),sorted.end());', 'auto sorted=k;sort(sorted.begin(),sorted.end());if(!allowed.at(sorted))continue;int id=highLinks.size();highLinks.push_back({k,d});')
 (p/'marked_partners.cpp').write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'marked_partners.cpp','-o',p/'marked_partners'],check=True)
def run(ids):
 batch=p/'marked_partner_roots.txt';batch.write_text(''.join(f'{i} 1\n' for i in ids));subprocess.run([p/'marked_partners','18','19',base/'tokens.txt',base/'all_links.txt',cells,batch,p/'marked_partner_out.txt'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(list(map(int,sys.argv[1:])))
