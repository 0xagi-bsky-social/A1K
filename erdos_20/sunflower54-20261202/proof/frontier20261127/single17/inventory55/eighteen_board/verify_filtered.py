"""Integrally reconstruct the two-mark maxima using incidence degrees and subset enumeration."""
from prepare18 import here,old,replace
import subprocess
raw=(old/'verify_marks_nov27.cpp').read_text()
raw=replace(raw,'if(bit_width(unsigned(used))>=board)continue;','if(bit_width(unsigned(used))>=board||d<8||d>14)continue;')
raw=replace(raw,'        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){', '''
        int degree[board]{},minimum[20]{},links[20]{};
        for(int j=0;j<d;j++)for(int v:triples[j])degree[v]++;
        for(int j=0;j<d;j++){
            int sum=-3;for(int v:triples[j])sum+=degree[v];minimum[j]=sum;
            for(int k=0;k<d;k++)if(j!=k&&(rows[k]&rows[j]))links[j]|=1<<k;
        }
        bool has[10]{};int full=1<<d;vector<unsigned char>complete(full);complete[0]=1;
        for(int m=1;m<full;m++){int b=m&-m,z=m^b;
            complete[m]=complete[z]&&(links[countr_zero(unsigned(b))]&z)==z;
            if(complete[m])has[min(9,popcount(unsigned(m)))]=true;}
        for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
            bool ok=!has[9]&&(degree[x]||!has[8]);
            for(int j=0;j<d;j++)if(minimum[j]>2*d-11+3*bool(rows[j]&(1u<<x)))ok=false;
            if(!ok)continue;''')
cpp=here/'verify_filtered.cpp';cpp.write_text(raw)
for n,folder in [(18,here),(17,here.parent/'seventeen_board')]:
    exe=here/f'verify_filtered{n}';subprocess.run(['g++','-O3','-std=c++20','-march=native','-DCHECK_BOARD='+str(n),str(cpp),'-o',str(exe)],check=True)
    subprocess.run([str(exe),str(here.parent/'physical_second.txt'),str(folder/'exact.txt'),str(folder/'role.txt')],check=True)
