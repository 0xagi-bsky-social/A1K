#include <array>
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
using namespace std;
int viaToken(int d,array<int,3> t){int b=0,s=0;for(int a:t){assert(a>=0&&a<8);b+=a/4;s+=a%4;}int z=d-1-b-s;assert(z>=0);return 3*(d+z)-b;}
int main(int argc,char**argv){assert(argc==3);ifstream file(argv[1]),cells(argv[2],ios::binary);assert(file&&cells);int stars=0,flags=0,rows=0;
 for(string l;getline(file,l);){istringstream in(l);int d;in>>d;if(d<9||d>15)continue;vector<int> k(d);for(int&r:k)in>>r;
  for(int r:k){array<int,3>t{};int j=0;for(int m=r;m;m&=m-1){int q=m&-m;for(int a:k)if(a!=r)t[j]+=int((a&r)==q)+4*int((a&r)==(r^q));j++;}
   int b=0,z=0;for(int a:k){int n=popcount(unsigned(a&r));b+=n==2;z+=n==0;}assert(viaToken(d,t)==3*(d+z)-b);flags++;}stars++;}
 array<uint8_t,16>c;while(cells.read(reinterpret_cast<char*>(c.data()),16)){int sum=0;for(int v:c)sum+=v;assert(sum==55&&c[15]==1);int charge=0;
  for(int i=0;i<4;i++){int d=0;for(int m=0;m<16;m++)if(m>>i&1)d+=c[m];array<int,3>t{};int h=0;
   for(int j=0;j<4;j++)if(j!=i)t[h++]=c[(1<<i)|(1<<j)]+4*c[15^(1<<j)];charge+=viaToken(d,t);}
  assert(charge==6*(56-c[0]));rows++;}
 cout<<"full stars "<<stars<<" site-row charges "<<flags<<" full corner records "<<rows<<" all charge identities agree"<<endl;
}
