"""Traverse all physical placements for the four compulsory high-template pairs of a six-site."""
from pathlib import Path
import subprocess,sys,os
here=Path(__file__).resolve().parent
q=here.parents[1]/'frontier20261127'
v=int(sys.argv[1]);assert v in (17,18)
s=(here/f'degreecover55_{v}.cpp').read_text().replace('minimumLower()==7&&minimumUpper()==12','minimumLower()==6&&minimumUpper()==12')
def edit(a,b):
    global s
    assert s.count(a)==1,a;s=s.replace(a,b)
edit('if(H.d==D&&secondWeight>firstWeight)return;','')
edit('w=choice.d==D?min(choice.w,firstWeight):choice.w;', 'w=choice.w;')
edit('reciprocal.load(ecap,D,weight(root.f))','reciprocal.load(ecap,D,981)')
edit('prices.add(kind,key,degree,w,ecap,D,firstWeight,vp,vq);','prices.add(kind,key,degree,w,ecap,D,981,vp,vq);')
edit('prices.add(kind,key,degree,w,ecap,D,firstWeight);','prices.add(kind,key,degree,w,ecap,D,981);')
p=s.index('        if(deficit<0){cout<<"degree sum impossible"')
r=s.index('        if(debugTemplate>=0){',p)
s=s[:p]+'''#endif
        assert(pt==-1 && D==15 && ecap==15 && (V==17||V==18));
        vector<const Template*> degree15;for(const auto& h:all)if(h.d==15)degree15.push_back(&h);
        assert(degree15.size()==67);set<tuple<int,int,int>> placements;
        ifstream rolesFile("FILE_PATH");int t,a,j,b;
        while(rolesFile>>t>>a>>j>>b)if(t==index){
            const auto& other=*degree15.at(j);
            placements.emplace(root.orbit.at(a),j,other.orbit.at(b));
        } assert(!placements.empty());
        for(auto [i,other,u]:placements){
            question(root.f,i);match(*degree15.at(other),u);
        }
        cout<<"selected unweighted root orbits "<<placements.size()<<" ";
'''.replace('FILE_PATH',str(here/'six_pair_roles.txt'))+s[r:]
src=here/f'six_high_pairs{v}.cpp';src.write_text(s)
flags=(here/f'degreecover55_{v}.flags').read_text().split()
flags=[f for f in flags if f not in ('DONOR_SELECTION','SEGMENT_JOURNAL')]
exe=here/f'six_high_pairs{v}'
subprocess.run(['g++','-std=c++20','-O3','-march=native',*['-I'+str(z)for z in (q/'board18_general',q/'single16',q/'single16/reciprocal18',q.parent/'frontier20261120_push/next')],*['-D'+f for f in flags],str(src),'-o',str(exe)],check=True)
for i in (37,41,52):
    print('begin',i,flush=True)
    subprocess.run([exe,'55','15',str(i),'-1'],cwd=q/f'board{v}_general',env=dict(os.environ,SUN18_MINIMUM_LOWER='6',SUN18_MINIMUM_UPPER='12'),check=True)
