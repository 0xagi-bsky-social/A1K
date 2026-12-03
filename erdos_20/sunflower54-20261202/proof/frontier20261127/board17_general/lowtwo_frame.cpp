// All literal projections of each high star onto the union of the two rows of
// a degree-two site. Source sites outside that union may have arbitrary names.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
#include <cstdint>
using namespace std;
vector<int> verts(int r){vector<int> z;for(;r;r&=r-1)z.push_back(countr_zero(unsigned(r)));return z;}
int tag(const vector<int>& f,int row){
    vector<int> a;for(int x:verts(row)){
        int b=0;for(int r:f)if(r!=row)b+=4*((r&row)==(row^(1<<x)))+((r&row)==(1<<x));a.push_back(b);
    }
    sort(a.begin(),a.end());return a[0]*64+a[1]*8+a[2];
}
bool wanted(int d,int t,int overlap){
    if(d==13)return overlap==1&&t==9;
    if(d!=14)return false;
    return t==10||(overlap==1&&(t==18||t==76))||(overlap==2&&t==73);
}
using Key=uint64_t;
Key mix(Key x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
Key pairKey(const vector<int>& f,const array<int,24>& names,int other){
    array<int,24> adj{};int active=0;
    for(int r:f)if(r&other){int e=r^other,a=countr_zero(unsigned(e)),b=bit_width(unsigned(e))-1;adj[a]|=1<<b;adj[b]|=1<<a;active|=e;}
    array<Key,24> colors{};for(int a:verts(active))colors[a]=mix(64*names[a]+popcount(unsigned(adj[a])));
    for(int j=0;j<3;j++){
        auto old=colors;for(int a:verts(active)){Key sum=0;for(int b:verts(adj[a]))sum+=old[b];colors[a]=mix(old[a]+7*mix(sum));}
    }
    Key key=0;for(int a:verts(active))key+=colors[a];return key;
}
int main(int argc,char**argv){
    if(argc!=3)return 2;int ov=stoi(argv[1]);if(ov!=1&&ov!=2)return 3;
    int R=15,S=ov==1?113:51,frame=R|S;ifstream in("all_links.txt");ofstream out(argv[2]);
    if(!in||!out)return 4;
    vector<vector<int>> stars;string line;
    while(getline(in,line)){
        istringstream is(line);int d,t;is>>d;if(d!=13&&d!=14)continue;
        vector<int> f;while(is>>t)f.push_back(t);if(int(f.size())!=d)return 5;stars.push_back(f);
    }
    for(int site:verts(frame^1)){
        set<vector<Key>> options;
        int P=1<<site, anchor=R&P?R:S,other=anchor==R?S:R;
#ifdef EMPTY_ANCHOR
        set<vector<Key>> target;
        ifstream frames("lowtwo_pair_surviving_frames"+to_string(ov)+".txt");if(!frames)return 7;
        while(getline(frames,line)){
            istringstream ss(line);int trace,n;vector<Key> projection;bool empty=false;
            while(ss>>trace>>n){if(trace==0&&n>0)empty=true;if(trace&P)for(int j=0;j<n;j++)projection.push_back(trace);}
            if(!empty)continue; // separate site-splitting argument when the overlap is one
            sort(projection.begin(),projection.end());target.insert(projection);
        }
#endif
        for(const auto& f:stars){
            int used=0,deg[24]{};for(int r:f)for(int x:verts(r)){used|=1<<x;++deg[x];}
            for(int r0:f){int t=tag(f,r0);if(!wanted(f.size(),t,ov))continue;
                auto src=verts(r0),names=verts(anchor^P);
                do{
                    array<int,24> image{};int initial=0,low=-1;
                    for(int i=0;i<3;i++){image[src[i]]=1<<names[i];initial|=1<<src[i];if(names[i]==0)low=src[i];}
                    if(low<0||deg[low]!=1+int(bool(other&P)))continue;
                    auto rest=verts(frame^anchor);
                    auto assign=[&](auto&&self,int j,int taken)->void{
                        if(j<int(rest.size())){
                            self(self,j+1,taken);
                            for(int x:verts(used^taken)){
                                image[x]=1<<rest[j];self(self,j+1,taken|(1<<x));image[x]=0;
                            }
                            return;
                        }
                        vector<Key> sig;int mateA=0,mateB=0,countA=0,countB=0,t0=-1,t1=-1;
                        for(int r:f){
                            int proj=P;for(int a:verts(r))proj|=image[a];
                            if(proj&1 && proj!=R && proj!=S)return;
                            if(proj==R){countA++;t0=tag(f,r);}
                            if(proj==S){countB++;t1=tag(f,r);}
                            mateA+=!(proj&R);mateB+=!(proj&S);sig.push_back(proj);
                        }
                        if(countA!=int(bool(R&P))||countB!=int(bool(S&P)))return;
                        if((countA&&!wanted(f.size(),t0,ov))||(countB&&!wanted(f.size(),t1,ov)))return;
                        if(mateA>11||mateB>11)return;
#ifdef EMPTY_ANCHOR
                        auto sorted=sig;sort(sorted.begin(),sorted.end());if(!target.count(sorted))return;
#ifdef EIGHT_LOCAL
                        vector<Key> actual;
                        for(int rr:f){int full=P;for(int x:verts(rr))full|=image[x]?image[x]:(1<<(7+x));actual.push_back(full);}
                        sort(actual.begin(),actual.end());options.insert(actual);
#else
                        int fresh=used^taken;
                        for(int W=fresh;;W=(W-1)&fresh){
                            if(popcount(unsigned(W))<=4){
                                vector<Key> next;bool possible=true;
                                for(int i=0;i<int(f.size());i++){
                                    int hit=popcount(unsigned(f[i]&W));
                                    if((!(sig[i]&R)||!(sig[i]&S))&&!hit){possible=false;break;}
                                    next.push_back((sig[i]<<3)|hit);
                                }
                                if(possible){sort(next.begin(),next.end());options.insert(next);}
                            }
                            if(!W)break;
                        }
#endif
#else
                        sort(sig.begin(),sig.end());sig.insert(sig.begin(),{f.size(),Key(t0+1),Key(t1+1)});
                        for(int q:verts(frame^P^1)){
                            int otherSrc=0;for(int s:verts(used))if(image[s]==(1<<q))otherSrc=1<<s;
                            sig.push_back(pairKey(f,image,otherSrc));
                        }
                        options.insert(sig);
#endif
                    };
                    assign(assign,0,initial);
                }while(next_permutation(names.begin(),names.end()));
            }
        }
        for(const auto& sig:options){out<<site;for(Key v:sig)out<<' '<<v;out<<'\n';}
        cout<<"overlap "<<ov<<" frame site "<<site<<" legal full-link projections "<<options.size()<<endl;
    }
}
