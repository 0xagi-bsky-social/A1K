// Maximum link weights at each possible peak-incidence pattern on a seventeen-site board.
#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <vector>
using namespace std;
using Pattern=array<int,6>;
int main(int argc,char**argv){
    assert(argc==4);ifstream f(argv[1]);ofstream out(argv[2]);int cap=stoi(argv[3]);assert(f&&out);
    map<Pattern,int> W;
    for(string l;getline(f,l);){
        istringstream in(l);int d;in>>d;if(d!=14)continue;
        vector<unsigned>K(d);array<int,16> deg{};unsigned used=0;
        for(auto& r:K){in>>r;used|=r;}if(used>=65536)continue;
        int w=3*d*d;for(unsigned a:K){for(unsigned b:K)w+=3*int(!(a&b))-int(popcount(a&b)==2);for(int i=0;i<16;i++)deg[i]+=a>>i&1;}
        unsigned flags=0;for(int i=0;i<16;i++)if(deg[i]<=cap)flags|=1u<<i;
        for(unsigned m=flags;;m=(m-1)&flags){
            int h=1+popcount(m);if(5<=h&&h<=13){
                Pattern pat{};pat[0]=h;
                for(auto r:K){int n=1+popcount(r&m);++pat[n];}
                W[pat]=max(W[pat],w);
            }if(!m)break;
        }
    }
    for(auto [key,w]:W){for(int k:key)out<<k<<' ';out<<w<<'\n';}
    cout<<"peak codegree cap "<<cap<<" number of occupancy patterns "<<W.size()<<endl;
}
