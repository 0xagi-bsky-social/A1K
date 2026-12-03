"""Optional injective matching look-ahead for the physical two-maximum traversal."""
from search import here,src,raw,prev,change
from polar_solver import run
import subprocess,sys

def build(v):
    name='cohigh' if v==18 else 'cohigh17'
    s=(here/(name+'.cpp')).read_text()
    s=change(s,'                size_t base=fixed.size();','''                // Any completion restricts to a matching on the remaining source labels.
                // Use optimistic target domains without unassigned-unassigned constraints.
                if(depth>=2 && depth%2==0 && int(order.size())-depth>=3){
                    int unionMask=0, singleton=0,left=0, tight=0;
                    array<int,V> domains{};
                    for(int j=depth;j<int(order.size());j++){
                        int z=order[j];
                        int a=reciprocal.restrict(free&imageMask[z],z,labels,order,depth,mapping);
                        if(!a || ((a&(a-1))==0 && (a&singleton))){pruned++;return;}
                        if((a&(a-1))==0)singleton|=a;
                        tight+=pop(a)<=3;
                        domains[left++]=a;unionMask|=a;
                    }
                    if(pop(unionMask)<left){pruned++;return;}
                    if(tight>=2 && left>=4){
                        array<int,V> owners;owners.fill(-1);
                        auto augment=[&](auto&& rec,int slot,int& seen)->bool{
                            int choices=domains[slot]&~seen;
                            while(choices){
                                int a=choices&-choices;choices^=a;if(seen&a)continue;
                                seen|=a;int y=countr_zero(unsigned(a)),prev=owners[y];
                                if(prev<0 || rec(rec,prev,seen)){owners[y]=slot;return true;}
                            }
                            return false;
                        };
                        for(int j=0;j<left;j++){int seen=0;if(!augment(augment,j,seen)){pruned++;return;}}
                    }
                }
                size_t base=fixed.size();''')
    c=here/f'forward{v}.cpp';c.write_text(s)
    flags=(here/(name+'.flags')).read_text().split()
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-I'+str(src),'-I'+str(raw),'-I'+str(prev/'single16/reciprocal18'),*['-D'+f for f in flags],c,'-o',here/f'forward{v}'],check=True)
if __name__=='__main__':
    v=int(sys.argv[1]);assert v in (17,18)
    if sys.argv[2]=='build':build(v)
    else:run(v,list(map(int,sys.argv[2:])),False,engine='forward')
