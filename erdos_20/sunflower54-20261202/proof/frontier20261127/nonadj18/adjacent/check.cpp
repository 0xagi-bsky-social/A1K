#define main conventional_nonadjacent_main
#include "../nonadj.cpp"
#undef main
template<class T> vector<T> parse(string path){
    ifstream f(path);assert(f);T v;vector<T> out;while(f>>v)out.push_back(v);return out;
}
int main(int argc,char**argv){
    if(argc!=5&&argc!=6&&argc!=7)return 2;
    int target=argc>=6?stoi(argv[5]):18,source=argc>=7?stoi(argv[6]):18;
    string path=string(argv[1])+"/",farname=argv[2];
    auto first=parse<Mask>(path+"fixed"),shared=parse<Mask>(path+"shared");
    int k=shared.size();assert(first.size()+k==source);
    OrientedSide A(path+"near",stoi(argv[3])), B("../orient_"+farname+".txt",stoi(argv[4]));
    ifstream inputs(path+"boards");int n,bid=0,global=0;long long layouts=0,traces=0,kept=0,empty=0,open=0;
    while(inputs>>n){
        vector<int> l(A.n),r(B.n);for(auto&i:l)inputs>>i;for(auto&i:r)inputs>>i;
        Relative a,b;a.set(l,first);b.set(r,first);
        int width=B.faces.size(),height=A.faces.size();vector<int> sums(width*height);
        auto visit=[&](Mask t,Mask la,Mask lb,int h){
            ++traces;
            const auto& left=A.permitted(a.invalid(t,la,A));if(left.empty())return;
            const auto& right=B.permitted(b.invalid(t,lb,B));if(right.empty())return;
            if(!h)empty++;else kept++;
            int cap=h==0?1000:h==1?20:h==2?6:h==3?2:1;
            if(h>0&&h<4){for(Mask s:first)cap-=((s&t)==t);for(Mask s:shared)cap-=((s&t)==t);}
            if(cap<=0)return;
            Word ha=(h>0&&h<4&&!(t&~a.support))?A.bySubset[la]:0;
            Word hb=(h>0&&h<4&&!(t&~b.support))?B.bySubset[lb]:0;
            for(int i:left){
                int count=cap-popcount(ha&A.faces[i]);if(count<=0)continue;
                for(int j:right)sums[i*width+j]+=max(0,count-popcount(hb&B.faces[j]));
            }
        };
        auto walk=[&](auto&& self,Mask t,Mask la,Mask lb,int h,int bound)->void{
            visit(t,la,lb,h);if(h==4)return;
            for(int x=0;x<bound;x++)self(self,t|(1u<<x),la|a.named[x],lb|b.named[x],h+1,x);
        };
        walk(walk,0,0,0,0,n);
        for(int i=0;i<height;i++)for(int j=0;j<width;j++){
            int ub=sums[i*width+j]+source+target-k;
            global=max(global,ub);if(ub>=55){open++;cout<<"open "<<bid<<' '<<i<<' '<<j<<' '<<ub<<'\n';}
        }
        ++bid;layouts+=width*height;
    }
    cout<<"summary "<<argv[1]<<" codegree "<<k<<" boards "<<bid<<" layouts "<<layouts<<" traces "<<traces<<" retained "<<kept<<" empty "<<empty<<" total_upper "<<global<<" open55 "<<open<<endl;
}
