from pathlib import Path
import subprocess
p=Path(__file__).resolve().parent
s=(p/'exceptional_star.cpp').read_text().replace('if(int(F.size())==need){completions++;return;}','''if(int(F.size())==need){completions++;out<<i<<' '<<r;for(auto P:K)out<<' '<<(P|(1u<<(v-1)));for(auto y:F)out<<' '<<y;out<<'\\n';return;}''').replace("if(completions){open++;out<<i<<' '<<r<<' '<<trace<<' '<<A.size()<<' '<<mult<<' '<<completions<<'\\n';}","if(completions)open++;")
(p/'frames.cpp').write_text(s)
subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'frames.cpp','-o',p/'frames'],check=True)
for v,d in ((17,15),(18,16),(18,15)):
 subprocess.run([p/'frames',p.parents[1]/'frontier20261120_push/next/all_links.txt',str(v),str(d),p/f'frames_{v}_{d}.txt'],check=True)
