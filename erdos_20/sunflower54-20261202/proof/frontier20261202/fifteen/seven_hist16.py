"""Test each fixed seven-point placement and exact histogram on the complete degree-sixteen root."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent
six=p.parent/'sixteen';base=p.parents[1]/'frontier20261120_push/next';cells=p.parents[1]/'frontier20261127/triple_moments/cells_55_16_18.bin'
program=p/'seven_hist16'
if sys.argv[1]=='build':
 s=(six/'joint_partners.cpp').read_text()
 def rep(a,b):
  global s
  assert s.count(a)==1,a;s=s.replace(a,b)
 rep('int main(int argc', 'using Grade=array<int,10>;\n#include "'+str(six/'assignment_bounds.hpp')+'"\nint main(int argc')
 rep('vector<int> physicalWeight;', 'vector<int> physicalWeight;map<int,int> sevenIndex;')
 rep('phys[k]=i;physicalWeight','phys[k]=i;if(d==7){int r=sevenIndex.size();sevenIndex[i]=r;}physicalWeight')
 rep('physicalId.push_back(d>=11?phys.at(sorted):-1);','physicalId.push_back(phys.at(sorted));')
 # Keep identifiers only for the scarce seven-links in this test.
 rep('if(physicalId[role.ix]>=0)origin','if(star.d==7)origin')
 rep('int nodes=0;auto solve=', '''ifstream tails("'''+str(six)+'''/seven_tail_"+to_string(id)+".txt");assert(tails);int place=0;
        vector<array<int,9>> sevenRecords;{ifstream file("'''+str(six/'seven_sorted_prices.txt')+'''");assert(file);array<int,9> entry;while(file>>entry[0]){for(int j=1;j<9;j++)file>>entry[j];if(entry[1]==id)sevenRecords.push_back(entry);}}
        for(string tail;getline(tails,tail);){istringstream fields(tail);Grade hist;int total=0,occupied=0;for(int j=0;j<10;j++){fields>>hist[j];total+=(j+7)*hist[j];occupied+=hist[j];}assert(total==220&&occupied==18&&hist[9]==1);string separator;fields>>separator;assert(separator=="|");int fixedSeven=0,y7;while(fields>>y7)fixedSeven|=1<<y7;assert(popcount(unsigned(fixedSeven))==hist[0]);
        array<set<int>,17> eligibleSeven;for(auto& z:sevenRecords){int link=z[0],v=z[2],upper=z[8];Grade need{};need[0]=1;for(int j=0;j<5;j++)need[5+j]=z[3+j];bool ok=true;for(int j=0;j<10;j++){if(need[j]>hist[j])ok=false;else if(j<9)upper+=(hist[j]-need[j])*maxW[j+7];}if(ok&&upper>=12228)eligibleSeven[v].insert(link);}
        Dom start=dom;bool initial=feasible;for(int y=0;y<span;y++){auto& pool=start[y];auto en=remove_if(pool.begin(),pool.end(),[&](int n){int d=opts[y][n][0];if(!hist[d-7]||bool(fixedSeven>>y&1)!=(d==7))return true;if(d!=7)return false;for(int t:origins[y][n])if(eligibleSeven[y].count(sevenIndex.at(t/32)))return false;return true;});pool.erase(en,pool.end());if(pool.empty())initial=false;}
        int nodes=0;auto solve=''')
 a=s.index('                const int limit=');b=s.index('                    auto& pool=active[miss];',a)
 s=s[:a]+'''                const int target=aa*(12228-weight(k))+bb*(3552-weight(k));
                int grades[19][10]{};for(auto& row:grades)fill(row,row+10,-99999);
                grades[17][9]=0;
                for(int y=0;y<17;y++)for(int d=7;d<=15;d++)if(hist[d-7]&&mx[y][d]>=0&&bool(fixedSeven>>y&1)==(d==7))grades[y][d-7]=mx[y][d];
                AssignmentBounds bound(Vec(18,1),hist,grades);if(bound.optimum<target)return 0;
                for(int miss=0;miss<span;miss++){
                    for(int d=7;d<=15;d++)thresholds[m][miss][d]=target-bound.rest[miss][d-7];
'''+s[b:]
 a=s.index('            ofstream mark(');s=s[:a]+'''            return 1;
        };int answer=initial?solve(solve,start):0;zeros+=answer==0;open+=answer==1;processed++;
        res<<id<<" "<<place<<" "<<answer<<" "<<nodes<<"\\n";res.flush();cout<<"root "<<id<<" place "<<place<<" status "<<answer<<" nodes "<<nodes<<endl;place++;}
    }cout<<"total "<<processed<<" zero "<<zeros<<" local "<<open<<endl;
}
'''
 f=program.with_suffix('.cpp');f.write_text(s);subprocess.run(['g++','-std=c++20','-O3','-march=native',str(f),'-o',str(program)],check=True)
else:
 ids=list(map(int,sys.argv[1:]));batch=p/'seven_hist16_wanted.txt';batch.write_text(''.join(f'{i} 1\n'for i in ids));subprocess.run([program,'18','19',base/'tokens.txt',base/'all_links.txt',cells,batch,p/'seven_hist16_cases.txt'],check=True)
