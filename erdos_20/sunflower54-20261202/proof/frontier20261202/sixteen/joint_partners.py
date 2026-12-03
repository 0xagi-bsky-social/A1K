"""Couple every oriented spoke token with its actual four cell counts."""
from marked_partners import p,base,cells
import subprocess,sys

def build():
 s=(p/'marked_partners.cpp').read_text();s=s.replace('array<set<T>,512> choices,oriented;','array<set<T>,512> choices,oriented;map<pair<int,int>,int> joint;')
 a='tagged[j]=w;';b='''int u=0,v=0;for(int h=0;h<3;h++)if(h!=j){if(!u)u=1<<p[h];else v=1<<p[h];}
                int m=1<<y,f=0;for(int mask:{m,m|u,m|v,m|u|v})f=32*f+c[mask];
                auto it=joint.emplace(make_pair(w,f),joint.size()+1).first;tagged[j]=it->second;''';assert s.count(a)==1;s=s.replace(a,b)
 a='value[34+ai]=w;';b='''int u=-1,v=-1;for(int x:face[ai])if(x!=y){if(u<0)u=maplet[x];else v=maplet[x];}
                        array<int,4> cnt{};for(int z:star.k)if(!(z>>role.x&1))++cnt[((z>>u)&1)+2*((z>>v)&1)];
                        int packed=0;for(int c:cnt)packed=32*packed+c;auto jt=joint.find({w,packed});if(jt==joint.end())return;value[34+ai]=jt->second;''';assert s.count(a)==1;s=s.replace(a,b)
 a=s.index('                        word.push_back(-shape(graph));');b=s.index('                        auto [it,added]',a)
 s=s[:a]+'''                        array<Vec,17> nb;int used=0;for(int e:graph){auto vs=verts(e);nb[vs[0]].push_back(vs[1]);nb[vs[1]].push_back(vs[0]);used|=e;}
                        vector<Vec> parts;while(used){int u=countr_zero(unsigned(used)),component=1<<u;
                            for(int prev=0;prev!=component;){prev=component;for(int j:verts(component))for(int v:nb[j])component|=1<<v;}
                            bool cycle=true;for(int j:verts(component)){assert(nb[j].size()<=2);if(nb[j].size()==1)cycle=false;}
                            Vec best;for(int a:verts(component))if(cycle||nb[a].size()==1)for(int next:nb[a]){
                                Vec trace{int(cycle),color[a]};int prev=a,b=next;
                                while(b!=a){trace.push_back(color[b]);if(nb[b].size()==1)break;int c=nb[b][0]+nb[b][1]-prev;prev=b;b=c;}
                                if(best.empty()||trace<best)best=move(trace);
                            }assert(!best.empty());parts.push_back(move(best));used^=component;}
                        sort(parts.begin(),parts.end());for(auto& v:parts){word.push_back(-1);word.insert(word.end(),v.begin(),v.end());}
'''+s[b:]
 s=s.replace(str(p/'partners16_'),str(p/'joint16_'))
 (p/'joint_partners.cpp').write_text(s);subprocess.run(['g++','-O3','-std=c++20','-march=native',p/'joint_partners.cpp','-o',p/'joint_partners'],check=True)
def run(ids):
 batch=p/'joint_partner_roots.txt';batch.write_text(''.join(f'{i} 1\n' for i in ids));subprocess.run([p/'joint_partners','18','19',base/'tokens.txt',base/'all_links.txt',cells,batch,p/'joint_partner_out.txt'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='build':build()
 else:run(list(map(int,sys.argv[1:])))
