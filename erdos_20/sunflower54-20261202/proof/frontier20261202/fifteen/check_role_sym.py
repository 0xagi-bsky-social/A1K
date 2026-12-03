"""Check the recovered admissible marked templates under automorphisms of both complete stars."""
from pathlib import Path
import subprocess,sys
p=Path(__file__).resolve().parent;q=p.parents[1]/'frontier20261120_push/next'
base=(p/'isolated_board17.cpp').read_text();a=base.index('struct Template{');b=base.index('#ifdef ROOT_ORBITS',a)
s='''#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <set>
#include <vector>
using namespace std;constexpr int V=17;
int pop(int a){return popcount(unsigned(a));}
vector<int> verts(int a){vector<int>v;for(;a;a&=a-1)v.push_back(countr_zero(unsigned(a)));return v;}
'''+base[a:b]+'''
int main(int argc,char**argv){ifstream f(argv[1]);assert(f);vector<int> roots;
 for(string l;getline(f,l);){istringstream in(l);Template h;in>>h.d;int m=0,v;while(in>>v){h.f.push_back(v);m|=v;}h.span=bit_width(unsigned(m));if(h.d>=12&&h.d<=15&&h.span<17)h.roles=representatives(h);if(h.d==15)roots.push_back(all.size());all.push_back(move(h));}
 int nr=0,nrecords=0;for(int i=0;i<67;i++){ifstream in(string(argv[2])+"/marked_domains17_"+to_string(i)+".txt");if(!in)continue;
    vector<vector<unsigned>> A(V,vector<unsigned>(all.size()));string term;int count=0;
    for(string line;getline(in,line);){istringstream s(line);string t;s>>t;if(t=="complete"||t=="excluded"){term=t;int j;s>>j;assert(i==j);continue;}int a=stoi(t),h,u;s>>h>>u;A[a][h]|=1u<<u;count++;}
    if(term.empty())continue;if(term=="excluded"){assert(!count);nr++;continue;}
    auto& root=all.at(roots.at(i));for(int a=0;a<root.span;a++)for(int j=0;j<int(all.size());j++){
       unsigned x=A[a][j];assert(x==A[root.orbit[a]][j]);if(!x)continue;auto& h=all[j];assert(11<h.d&&h.d<15);
       for(int u=0;u<h.span;u++)assert(((x>>u)&1u)==((x>>h.orbit[u])&1u));}
    nr++;nrecords+=count;
 }cout<<"physical tables checked "<<nr<<" paired roles "<<nrecords<<" all source and target orbit tests passed"<<endl;if(argc==4)assert(nr==67);
}
'''
src=p/'check_role_sym.cpp';exe=src.with_suffix('')
if sys.argv[1]=='build':
 src.write_text(s);subprocess.run(['g++','-O3','-std=c++20',str(src),'-o',str(exe)],check=True)
else:subprocess.run([exe,q/'pairwide_links.txt',p,*sys.argv[2:]],check=True)
