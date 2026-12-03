"""Reconstruct every donor role by assigning distinct target edges and both endpoint orientations."""
from pathlib import Path
import subprocess,tempfile,hashlib,json,sys
from price import here,parent,cases
src=(here/'anchored_ports.cpp').read_text()
begin=src.index('vector<Mapping> matches(');end=src.index('int shape(',begin)
code=r"""
vector<Mapping> matches(const Role&source,const Role&target){
 vector<Mapping> all;
 if(source.edges.size()!=target.edges.size()||source.vertices.size()!=target.vertices.size())return all;
 vector<int> targetImage(target.vertices.size(),-1),sourcePreimage(source.vertices.size(),-1);
 Mapping current;
 auto next=[&](auto&&recur,int edge,int used)->void{
  if(edge==int(target.edges.size())){all.push_back(current);return;}
  auto [a,b]=target.edges[edge];
  for(int k=0;k<int(source.edges.size());k++)if(!(used>>k&1)){
   auto [i,j]=source.edges[k];
   for(int order=0;order<2;order++,swap(i,j)){
    if((targetImage[a]>=0&&targetImage[a]!=i)||(targetImage[b]>=0&&targetImage[b]!=j))continue;
    if((sourcePreimage[i]>=0&&sourcePreimage[i]!=a)||(sourcePreimage[j]>=0&&sourcePreimage[j]!=b))continue;
    int pa=targetImage[a],pb=targetImage[b],pi=sourcePreimage[i],pj=sourcePreimage[j];
    targetImage[a]=i;targetImage[b]=j;sourcePreimage[i]=a;sourcePreimage[j]=b;
    current.push_back({k,i,j});recur(recur,edge+1,used|(1<<k));current.pop_back();
    targetImage[a]=pa;targetImage[b]=pb;sourcePreimage[i]=pi;sourcePreimage[j]=pj;
   }
  }
 };
 next(next,0,0);return all;
}
"""
def run():
 s=src[:begin]+code+src[end:];d=here/'port_edge_assign.cpp';d.write_text(s)
 exe='/tmp/sun_one14_port_recheck'
 subprocess.run(['g++','-O3','-std=c++20',d,'-o',exe],check=True)
 profiles={i:v for i,v,ns in cases()}
 for name in sys.argv[1:]:
  folder=here/name;cid,deg=map(int,name.removeprefix('anchor').split('_'));n=profiles[cid]
  flag=(parent/'price56_17' if n==17 else here)/'row_flags.txt'
  summary={}
  with tempfile.TemporaryDirectory() as tmp:
   test=Path(tmp)/'port.txt'
   for result in sorted(folder.glob('root*.json')):
    i=int(result.stem[4:]);ref=folder/f'ports{i}.txt';subprocess.run([exe,flag,folder/'inventory.txt',str(deg),str(i),test],check=True)
    assert test.read_bytes()==ref.read_bytes();summary[i]=hashlib.sha256(ref.read_bytes()).hexdigest()
  (folder/'port_coverage.json').write_text(json.dumps(summary,separators=(',',':'))+'\n')
  print('matched',name,len(summary),flush=True)
if __name__=='__main__':run()
