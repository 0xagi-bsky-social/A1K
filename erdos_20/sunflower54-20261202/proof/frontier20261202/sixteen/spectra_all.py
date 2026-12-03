from pathlib import Path
from coverage import here
from descend import replace_once
p=here.parent/'fifteen'/'spectra19.cpp';s=p.read_text()
s=s.replace('Counts=array<int,8>;using Row=array<int,13>;using Star=array<int,17>','Counts=array<int,10>;using Row=array<int,15>;using Star=array<int,18>')
s=s.replace('    ','    ')
s=replace_once(s,'set<int>keep;for(int i,z,n;eights>>i>>z>>n;)if(z)keep.insert(i);', '''set<int>keep;for(int i;eights>>i;)keep.insert(i);set<int> high{11,17,20,21,23,24,31,32,33,34,35};
 ifstream permitted("domain55.txt");assert(permitted);map<vector<int>,int> admissible;int dd,mm;
 while(permitted>>dd>>mm){vector<int> literals(dd);for(int& t:literals)permitted>>t;admissible[literals]=mm;}''')
s=s.replace('const int limit=12216','const int limit=12228').replace('int eight=0;','int seven=0,sixteen=0;')
s=replace_once(s,'if(d<8||d>15)continue;','if(d<7||d>16)continue;')
s=replace_once(s,'if(d==8&&!keep.count(eight++))continue;', '''if(d==7&&!keep.count(seven++))continue;if(d==16&&!high.count(sixteen++))continue;
  if(d<16){auto sorted=K;sort(sorted.begin(),sorted.end());if(!admissible.at(sorted))continue;}''')
s=s.replace('s[0]=d-8','s[0]=d-7').replace('d<8','d<7').replace('D.end())<8','D.end())<7').replace('r[5+D[i]-8]','r[5+D[i]-7]')
s=replace_once(s,'Row r{};r[0]=19-c[0];assert(r[0]>=0);','if(c[0]>19||count(D.begin(),D.end(),16)>1)continue;Row r{};r[0]=19-c[0];')
s=s.replace('yes&=g<=60','yes&=g<=59').replace('j<8','j<10').replace('j<17','j<18').replace('assert(delta>=1)','assert(delta>=3)')
s=replace_once(s,'auto screen=[&](){','''array<vector<int>,10> bygrade;
 for(int j=0;j<int(stars.size());j++)bygrade[stars[j][0]].push_back(j);
 map<array<int,10>,vector<int>> grouped;for(int j=0;j<int(rows.size());j++){
     array<int,10> h;for(int d=0;d<10;d++)h[d]=rows[j][5+d];grouped[h].push_back(j);}
 const int skip=0;auto screen=[&](){''')
s=replace_once(s,'nprof++;vector<int>s,r,cost(stars.size());for(int i=0;i<int(stars.size());i++)if(P[stars[i][0]])s.push_back(i);','''nprof++;if(nprof%250==0)cerr<<"screened "<<nprof-1<<" surviving "<<nlive<<endl;
  vector<int>s,r,cost(stars.size());for(int d=0;d<10;d++)if(P[d])s.insert(s.end(),bygrade[d].begin(),bygrade[d].end());''')
s=replace_once(s,'for(int i=0;i<int(rows.size());i++){bool ok=true;for(int j=0;j<10;j++)if(rows[i][j+5]>P[j])ok=false;if(ok)r.push_back(i);}', '''for(auto& [g,indices]:grouped){bool ok=true;for(int j=0;j<10;j++)if(g[j]>P[j])ok=false;if(ok)r.insert(r.end(),indices.begin(),indices.end());}''')
s=s.replace('<<rep<<\'\\n\';','<<rep<<endl;')
a=s.index('if(g==7){P[g]=left');b=s.index(' cout<<"support "',a)
s=s[:a]+'''if(g==9){P[g]=left;if(left==1&&sum==16)screen();return;}
  for(int n=0;n<=left;n++){int L=left-n,Z=sum-n*(g+7);if((g+8)*L>Z||16*L<Z)continue;P[g]=n;self(self,g+1,L,Z);}};
'''+s[b:]
(here/'spectrum_global16.cpp').write_text(s)
