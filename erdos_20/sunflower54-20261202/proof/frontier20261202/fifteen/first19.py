"""Match all fifteen oriented rows at an isolated degree-fifteen point under the nineteen-neighbor bound."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next';s=(p/'nineteen_eight.cpp').read_text()
def edit(a,b):
 global s
 assert a in s,a;s=s.replace(a,b)
edit('if(*min_element(D,D+4)!=8||','if(*min_element(D,D+4)<8||n15!=1||')
edit('if(D[x]!=8)','if(D[x]!=15)')
edit('if(d==8)lowLinks.push_back(k);','if(d==15)lowLinks.push_back(k);')
edit('if(d<11||d>15||span>=V)continue;','if(d<8||d>14||span>=V)continue;')
edit('*min_element(D,D+4)<8','*min_element(D,D+4)<9')
edit('if(d<8||d>14','if(d<9||d>14')
edit('for(int d=8;d<=15;d++)','for(int d=9;d<=15;d++)')
edit('using Option=array<int,35>','using Option=array<int,49>')
edit('array<int,8> typ','array<int,15> typ');edit('array<T,8> face','array<T,15> face');edit('rowOptions(8)','rowOptions(15)')
edit('i<8;i++','i<15;i++')
for a,b in (('[9+z]','[16+z]'),('[9+y]','[16+y]'),('[26+','[33+'),('[34]','[48]')):edit(a,b)
edit('int lo=8+8*(V-1-span),hi=8+15*(V-1-span);','int lo=15+8*(V-1-span),hi=15+15*(V-1-span);')
edit('15*(V-1)+8-220','15*V-220');edit('h+(d==15)<=4','h+(d==15)<=2');edit('for(int h=1;h<=4;h++)','for(int h=0;h<=2;h++)')
edit('if(++nodes>50000)','if(++nodes>300)')
edit('res<<id<<" "<<answer<<" "<<nodes<<"\\n";res.flush();','res<<id<<" "<<answer<<" "<<nodes<<"\\n";res.flush();cout<<"root "<<id<<" status "<<answer<<" nodes "<<nodes<<endl;')
exe=p/'first19'
if sys.argv[1]=='build':
 src=exe.with_suffix('.cpp');src.write_text(s);subprocess.run(['g++','-std=c++20','-O3',str(src),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);source=p/f'ordinary_peak{v}.txt';out=p/f'first19_{v}.txt'
 if len(sys.argv)>2:
   i=int(sys.argv[2]);source=p/f'first19_{v}_{i}.in';source.write_text(f'{i} 1\n');out=p/f'first19_{v}_{i}.out'
 subprocess.run([exe,str(v),'0',q/'tokens.txt',q/'all_links.txt',p/'cells55_m15_d19.bin',source,out],check=True)
