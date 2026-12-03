from search import here,src,raw,prev,change,sequence
from polar_solver import run
import subprocess,sys
def build(v):
    name='cohigh' if v==18 else 'cohigh17'
    s=(here/(name+'.cpp')).read_text()
    s=change(s,'struct Search {','#include "assignment.hpp"\nstruct Search {')
    s=change(s,'            for(int x=0;x<H.span;x++)if(x!=u){\n                auto k=ThirdStars::partial', '            for(int x=H.span;x<V-1;x++)coarseScore[x][y]=bestScore[y];\n            for(int x=0;x<H.span;x++)if(x!=u){\n                auto k=ThirdStars::partial')
    s=change(s,'            for(int j=0;j<PartialMarkPrices::count;j++)initialUpper[j]+=bestScore[y][j];\n        }','''        }
        vector<int> source,target;for(int a=0;a<V-1;a++){if(a!=u)source.push_back(a);if((1<<a)!=q)target.push_back(a);}
        auto adjusted=coarseScore;
        for(int j=0;j<PartialMarkPrices::count;j++){
            array<int,V> left{},right{};supportAssignment(coarseScore,source,target,j,left,right);
            for(int x:source)initialUpper[j]+=left[x];
            for(int y:target){bestScore[y][j]=right[y];initialUpper[j]+=right[y];}
            for(int x:source)for(int y:target)adjusted[x][y][j]-=left[x];
        }''')
    s=s.replace('bestScore[y],coarseScore[x][y],priceFloor','bestScore[y],adjusted[x][y],priceFloor')
    c=here/f'assignment{v}.cpp';c.write_text(s)
    flags=(here/(name+'.flags')).read_text().split()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'assignment{v}'],check=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':build(v)
    elif sys.argv[2]=='all':run(v,sequence(v),True,engine='assignment')
    else:run(v,list(map(int,sys.argv[2:])),False,engine='assignment')
