"""Construct all exact 49-row projections on six high points around half of a six-link."""
from pathlib import Path
import subprocess,sys
here=Path(__file__).resolve().parent
p=(here/'six_half.cpp').read_text()
p=p.replace('int V;', 'int V;vector<P> inverse(1);')
p=p.replace('r[j]=it->second;', 'if(add)inverse.push_back(data[j]); r[j]=it->second;')
start=p.index('        array<Rec,6> chosen;')
p=p[:start]+p[start:].replace('array<Rec,6> chosen;bool witness=false;', '''array<Rec,6> chosen;set<array<unsigned char,64>> spectra;long long visits=0;
        auto save=[&](){
            ++visits;array<int,64> profile{};int degreeSum=0;
            for(int mask=0;mask<64;mask++)if(popcount(unsigned(mask))>=2){
                auto pts=bits(mask);int u=pts[0],v=pts[1],co=0,unit=1;
                for(int j=0;j<7;j++)if(j!=u&&j!=v){if(mask>>j&1)co+=unit;unit*=2;}
                profile[mask]=inverse[chosen[u][v]][co];
            }
            for(int j=0;j<6;j++){
                int d=role[j].d;for(int r:half)if(r>>j&1)d--;
                for(int mask=0;mask<64;mask++)if(popcount(unsigned(mask))>=2&&(mask>>j&1))d-=profile[mask];
                if(d<0)return;profile[1<<j]=d;
            }
            int total=49;for(int j=1;j<64;j++)total-=profile[j];if(total<0)return;profile[0]=total;
            vector<int> literal;for(int a:half)literal.push_back(a|64);
            for(int m=0;m<64;m++)if(profile[m]&&popcount(unsigned(m))==4){if(profile[m]!=1)return;literal.push_back(m);}
            for(int i=0;i<int(literal.size());i++)for(int j=0;j<i;j++){
                int a=literal[i],b=literal[j];for(int m=0;m<64;m++)if(profile[m]&&m!=a&&m!=b)
                    if((m&a)==(a&b)&&(m&b)==(a&b))return;
                for(int m:literal)if(m!=a&&m!=b&&(m&a)==(a&b)&&(m&b)==(a&b))return;
            }
            array<unsigned char,64> result;for(int j=0;j<64;j++)result[j]=profile[j];spectra.insert(result);
        };bool witness=false;''')
p=p.replace('if(witness)return;if(rem.empty()){witness=true;return;}','if(rem.empty()){save();return;}')
p=p.replace('if(witness)break;', '')
p=p.replace('};search(search,sites);alive+=witness;', '''};search(search,sites);alive+=!spectra.empty();
        ofstream out(string(argv[5])+"_"+to_string(V)+"_"+to_string(id)+".txt");
        for(auto const& profile:spectra){for(int s:profile)out<<s<<' ';out<<'\\n';}
        cout<<"projection "<<id<<" complete overlaps "<<visits<<" distinct valid "<<spectra.size()<<endl;''')
p=p.replace('int leaf=stoi(argv[5]);', 'int leaf=1;')
(here/'project_six.cpp').write_text(p)
subprocess.run(['g++','-O3','-std=c++20',str(here/'project_six.cpp'),'-o',str(here/'project_six')],check=True)
