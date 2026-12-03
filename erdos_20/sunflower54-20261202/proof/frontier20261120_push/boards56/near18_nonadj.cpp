// Two noncooccurring roots. Keep nineteen of the first root's 19 or 20 members.
// The second root has two disjoint six-site P10 completions, with two faces missing.
#define main archived_nineteen_main
#include "../../frontier20261107/research/target56/two_large_roots/nineteen.cpp"
#undef main
struct Region { U badA,badB,hitA,hitB; int cap; };
int maxima[2]{};
long long survivors18[2]{},countLayouts[2]{};
void countBoard(const Block& l,const Block& r){
    ++boards;Rows L=triples(l),R=triples(r);array<vector<Region>,12> pass;
    auto visit=[&](U t){
        ++tracesTested;U badL=bads(t,L);bool useful=false;
        for(U orientation:shapes)if(pop(orientation&badL)<=1){useful=true;break;}
        if(!useful)return;
        U badR=bads(t,R);useful=false;
        for(U orientation:shapes)if(pop(orientation&badR)<=2){useful=true;break;}
        if(!useful)return;
        int k=pop(t),cap=k==0?100000:k==1?20:k==2?6:k==3?2:1;U hitL=0,hitR=0;
        if(k>0&&k<4){cap-=pop(fixedMask(t,pstar));hitL=fixedMask(t,L);hitR=fixedMask(t,R);}
        if(cap<=0)return;
        for(int i=0;i<12;++i)if(pop(shapes[i]&badL)<=1)pass[i].push_back({badL&shapes[i],badR,hitL&shapes[i],hitR,cap});
    };
    visit(0);
    for(int i=0;i<labelCount;++i){U a=1u<<i;visit(a);for(int j=0;j<i;++j){U b=a|(1u<<j);visit(b);for(int k=0;k<j;++k){U c=b|(1u<<k);visit(c);for(int h=0;h<k;++h)visit(c|(1u<<h));}}}
    for(int i=0;i<12;++i)for(int j=0;j<12;++j){
        ++shapePairs;U A=shapes[i],B=shapes[j];vector<U>aa,bb;
        for(U m=A;m;m&=m-1)aa.push_back(m&-m);
        for(U m=B;m;m&=m-1)bb.push_back(m&-m);
        int nine[10][10]{},eight[10][10]{};
        for(const auto& v:pass[i]){
            U badB=v.badB&B;int nb=pop(badB);if(nb>2)continue;
            int base=v.cap-pop(v.hitA)-pop(v.hitB&B);
            if(nb<=1){for(int x=0;x<10;++x){U u=aa[x];if(v.badA&~u)continue;
                int n=base+int(bool(v.hitA&u));for(int y=0;y<10;++y){U w=bb[y];if(!(badB&~w))nine[x][y]+=max(0,n+int(bool(v.hitB&w)));}
            }}
            if(v.badA)continue;
            for(int x=0;x<10;++x)for(int y=0;y<x;++y){U drop=bb[x]|bb[y];if(!(badB&~drop))eight[x][y]+=max(0,base+pop(v.hitB&drop));}
        }
        for(int x=0;x<10;++x)for(int y=0;y<10;++y){
            auto save=[&](int k,int val){++countLayouts[k];maxima[k]=max(maxima[k],val);if(val>=familySize-38){++survivors18[k];cout<<"open "<<boardID<<' '<<i<<' '<<j<<' '<<k<<' '<<x<<' '<<y<<' '<<val<<'\n';}};
            save(0,nine[x][y]);if(y<x)save(1,eight[x][y]);
        }
    }
}
int main(int argc,char**argv){
    if(argc!=6)return 2;int lo=atoi(argv[3]),hi=atoi(argv[4]);familySize=atoi(argv[5]);ifstream sf(argv[2]);U u;while(sf>>u)shapes.push_back(u);if(shapes.size()!=12)return 3;
    for(int k:{0,6})for(auto f:faces)if(!(k==6&&f==faces[0]))pstar.push_back((1u<<(k+f[0]))|(1u<<(k+f[1]))|(1u<<(k+f[2])));
    ifstream in(argv[1]);Block a,b;
    for(boardID=0;in>>labelCount;++boardID){for(int& z:a)in>>z;for(int& z:b)in>>z;if(boardID>=hi)break;if(boardID>=lo)countBoard(a,b);}
    cout<<"summary "<<lo<<' '<<hi<<" boards "<<boards<<" traces "<<tracesTested<<" placements "<<countLayouts[0]<<' '<<countLayouts[1]<<" maximum_outside "<<maxima[0]<<' '<<maxima[1]<<" open_at_total_"<<familySize<<' '<<survivors18[0]<<' '<<survivors18[1]<<'\n';
}
