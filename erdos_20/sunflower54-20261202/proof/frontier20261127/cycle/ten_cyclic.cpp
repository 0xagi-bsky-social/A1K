// Test the necessary edge deletions for a fourteen-point star in a cyclic blow-up.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int MAXC=24;
using Vec=array<int,MAXC>;
struct Test {
    int n,D,k,h,baseDeficit,allow;
    Vec e{},b{},a{},t{},tail{};
    long long models=0,tested=0,passed=0;
    ofstream& out;
    bool adjacent(int x,int y){int d=(x-y+h)%h;return k<=d && d<2*k;}
    bool canonical(){
        for(int s=0;s<h;s++)for(int dir:{-1,1}){
            for(int i=0;i<h;i++){int j=(s+dir*i+h)%h;
                if(e[j]<e[i])return false;if(e[j]>e[i])break;}
        }return true;
    }
    bool price(int internal){
        Vec demand{};int all=0;
        for(int j=0;j<h;j++){
            int q=min(max(0,t[j]-11),max(0,2-e[j]));
            // Every outside row with this predicted occupancy must either lose
            // enough star neighbors or lose enough edges to have degree <=18.
            demand[j]=(b[j]-a[j])*q;all+=demand[j];
        }
        if(all>2*(allow-internal))return false;
        // An independent set of classes cannot share any deletion between two
        // of its outside rows. Internal paid edges necessarily miss all such rows.
        for(int j=0;j<h;j++){
            int subtotal=0;
            for(int u=0;u<k;u++)subtotal+=demand[(j+u)%h];
            if(subtotal>allow-internal)return false;
        }
        return true;
    }
    void star(int j,int left,int internal){
        if(left>tail[j]||internal>allow)return;
        if(j==h){
            if(left)return;
            tested++;if(!price(internal))return;
            passed++;out<<k<<" "<<baseDeficit<<" "<<internal;
            for(int i=0;i<h;i++)out<<" "<<e[i];
            for(int i=0;i<h;i++)out<<" "<<a[i];
            out<<"\n";return;
        }
        for(int x=max(0,left-tail[j+1]);x<=min(left,b[j]);x++){
            a[j]=x;
            for(int y=0;y<h;y++)if(adjacent(j,y))t[y]+=x;
            star(j+1,left-x,internal+x*t[j]);
            for(int y=0;y<h;y++)if(adjacent(j,y))t[y]-=x;
        }
        a[j]=0;
    }
    void sizes(int j,int left){
        if(j<h){
            for(int i=0;i<=min(left,59-n);i++){e[j]=i;sizes(j+1,left-i);}e[j]=0;return;
        }
        if(left||!canonical())return;
        baseDeficit=0;
        for(int i=0;i<h;i++){
            b[i]=60-n-e[i]-e[(i+k)%h]-e[(i+h-k)%h];
            if(b[i]<=0)return;baseDeficit+=e[i]*b[i];
        }
        if(baseDeficit>D||(D-baseDeficit)%2)return;
        allow=(D-baseDeficit)/2;models++;
        tail[h]=0;for(int i=h-1;i>=0;i--)tail[i]=tail[i+1]+b[i];assert(tail[0]==n);
        star(0,14,0);
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;int n=stoi(argv[1]),D=stoi(argv[2]);ofstream out(argv[3]);
    for(int k=1;(60-n)*k-20<=D;k++){
        int E=(60-n)*k-20;if(E<0)continue;
        Test s{n,D,k,3*k-1,0,0,{},{},{},{},{},0,0,0,out};
        assert(s.h+1<MAXC);s.sizes(0,E);
        cout<<n<<" D "<<D<<" k "<<k<<" models "<<s.models<<" tested stars "<<s.tested<<" possible "<<s.passed<<endl;
    }
}
