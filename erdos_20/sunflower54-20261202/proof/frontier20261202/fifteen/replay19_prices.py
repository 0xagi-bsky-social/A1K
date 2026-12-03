"""Replay spectrum price certificates on the original full-link catalogue and four-corner records."""
from pathlib import Path
import subprocess,json,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
s=(p/'spectra19.cpp').read_text().replace('assert(argc==7)','assert(argc==8)').replace('if(d<8||d>15)','if(d<9||d>15)').replace('if(*min_element(D.begin(),D.end())<8)continue','if(*min_element(D.begin(),D.end())<9||c[0]>19)continue').replace('yes&=D[i]+D[j]>=max(19,16+co);','yes&=D[i]+D[j]>=max(19,16+co)&&!(D[i]==15&&D[j]==15&&co>(v==17?0:1));')
s=s.replace('left<=4','left<=3').replace('go(go,0,v,220);','go(go,1,v,220);')
s=s.replace('auto screen=[&](){','''struct Certificate {long long scale,eta,upper;map<int,long long>price;};map<Counts,Certificate> cert;
 ifstream ff(argv[7]);assert(ff);int signedCount=0,unresolved=0,nj;
 while(ff>>nj){assert(nj==8);Counts key;for(int& x:key)ff>>x;Certificate c;int ne;ff>>c.scale>>c.eta>>c.upper>>ne;for(int j=0;j<ne;j++){int i;long long w;ff>>i>>w;c.price[i]=w;}assert(ff);assert(!cert.count(key));cert[key]=c;}
 auto screen=[&](){''')
s=s.replace('nlive++;nd=max(nd,delta);','''nlive++;nd=max(nd,delta);
  auto it=cert.find(P);if(it==cert.end()){unresolved++;}else{
   auto& C=it->second;assert(C.eta<=C.scale&&C.scale>0);array<long long,8> maxs;maxs.fill(-(1ll<<60));long long maxr=-(1ll<<60),value=6*C.eta;
   for(int i:s){auto& k=stars[i];long long a=C.scale*k[1];for(int j=2;j<2+8+k[0];j++)a-=C.price[k[j]];maxs[k[0]]=max(maxs[k[0]],a);}
   for(int i:r){auto& k=rows[i];long long a=-6*C.eta*k[0];for(int j=1;j<=4;j++)a+=C.price[k[j]];maxr=max(maxr,a);}value+=55*maxr;
   for(int j=0;j<8;j++)if(P[j]){assert(maxs[j]>-(1ll<<50));value+=P[j]*maxs[j];}
   assert(value==C.upper&&value<12216*C.scale);signedCount++;}''')
s=s.replace('<<nd<<endl;','<<nd<<" signed certificates "<<signedCount<<" unresolved "<<unresolved<<endl;assert(signedCount==int(cert.size()));')
exe=p/'replay19_prices'
if sys.argv[1]=='build':
 f=exe.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(f),'-o',str(exe)],check=True)
else:
 v=int(sys.argv[1]);inputfile=p/f'spectrum19_witnesses{v}.txt'
 with inputfile.open('w')as out:
  for doc in sorted((p/'spectrum19_certificates').glob(f'{v}_*.json')):
   d=json.loads(doc.read_text());xs=[8,*d['p'],d['scale'],d['eta'],d['upper'],len(d['prices'])]
   for k,w in d['prices'].items():xs.extend([int(k),w])
   print(*xs,file=out)
 subprocess.run([exe,str(v),q/'tokens.txt',q/'all_links.txt',p.parents[1]/'frontier20261127/triple_moments/cells_55_15_18.bin',p/f'nineteen8_{v}.txt',p/f'replay19_spectra{v}.txt',inputfile],check=True)
