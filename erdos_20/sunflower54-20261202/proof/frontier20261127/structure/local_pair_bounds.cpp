// Exhaust all multiplicities of nonempty proper traces on a four-element row.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using A=array<int,4>;
using P=array<int,6>;
struct Core{A d;P joint;int count;};
int main(int argc,char**argv){
    if(argc!=3&&argc!=4)return 2;
    bool h59=argc==4&&string(argv[3])=="hyp59";
    bool h60=h59||(argc==4&&string(argv[3])=="actual19");
    bool h61=h60||(argc==4&&string(argv[3])=="h61");
    bool revised=h61||(argc==4&&string(argv[3])=="second");
    int n=stoi(argv[1]);ifstream in(argv[2]);assert(in);
    vector<A> bounds[21];int x,y,z,h;string file;
    while(in>>x>>y>>z>>h>>file)bounds[h].push_back({x,y,z,0});
    vector<Core> cores;
    for(int v=0;v<65536;v++){
        int rem=v;array<int,16> cell{};cell[15]=1;
        for(int i=0;i<16;i++)if(popcount(unsigned(i))==2){cell[i]=rem%4;rem/=4;}
        for(int i=0;i<16;i++)if(popcount(unsigned(i))==3){cell[i]=rem%2;rem/=2;}
        Core c{};bool ok=true;
        for(int i=1;i<16;i++){c.count+=cell[i];for(int j=0;j<4;j++)if(i>>j&1)c.d[j]+=cell[i];}
        int pos=0;
        for(int i=0;i<4;i++)for(int j=0;j<i;j++,pos++)
            for(int mask=0;mask<16;mask++)if((mask>>i&1)&&(mask>>j&1))c.joint[pos]+=cell[mask];
        for(int q:c.joint)if(q>6)ok=false;
        if(ok)cores.push_back(c);
    }
    for(int m=14;m<=17;m++){
        array<int,7> best;best.fill(99);A sums{99,99,99,99};long long leaves=0;
        for(int a=0;a<=10;a++)for(int b=0;b<=10;b++)for(int c=b;c<=8;c++)for(int e=c;e<=10;e++){
            if(a>b||c+e>17||(revised&&(c+e>16||(e>=9&&c>=8))))continue;
            A u{a,b,c,e};
            for(const auto& k:cores){
                int g=n-k.count-a-b-c-e;if(g<0||g>20||b+c+e+2*g>(h61?61:62))continue;
                if(h60 && (c>=8 || b+c+e+2*g>60 || ((h59||g<=19)&&b+c+e+2*g>59)))continue;
                bool ok=true;for(auto w:bounds[g])if(e>=w[0]&&c>=w[1]&&b>=w[2]){ok=false;break;}
                if(!ok)continue;A d;int high=0;
                for(int i=0;i<4;i++){d[i]=k.d[i]+u[i];high+=d[i]>=16;
                    if(d[i]>m||(d[i]>=16&&d[i]<m)||d[i]<n-51)ok=false;
                    if(revised&&m==17&&d[i]==15)ok=false;
                    if(h60 && (d[i]<n-49||(m==17&&d[i]<n-48)))ok=false;
                    if(h61){
                        if(d[i]<n-50||(m==17&&d[i]<n-49)||(m==14&&d[i]<(n==56?8:6)))ok=false;
                        if(m==17&&d[i]!=17&&u[i]>=9)ok=false;
                    }}
                if(!ok||high>1)continue;
                for(int i=0,pos=0;i<4;i++)for(int j=0;j<i;j++,pos++)
                    best[k.joint[pos]]=min(best[k.joint[pos]],d[i]+d[j]);
                sort(d.begin(),d.end());int s=0;for(int i=0;i<4;i++){s+=d[i];sums[i]=min(sums[i],s);}
                leaves++;
            }
        }
        cout<<"N "<<n<<" degree cap "<<m<<" trace states "<<leaves<<" degree-sum minima by joint count";
        for(int j=1;j<=6;j++)cout<<' '<<best[j];cout<<" partial row sums";for(int s:sums)cout<<' '<<s;cout<<endl;
    }
}
