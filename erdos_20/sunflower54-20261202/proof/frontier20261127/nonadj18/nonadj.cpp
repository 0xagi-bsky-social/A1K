// Ordinary finite census for two noncooccurring degree-18 points on unbounded support.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
#include <cassert>
using namespace std;
using Word=uint64_t;
using Mask=uint32_t;
using Pattern=vector<int>;
struct OrientedSide {
    int n;
    vector<Word> faces;
    vector<Mask> triples;
    array<Word,128> bySubset{};
    array<array<Word,128>,128> forbidden{};
    unordered_map<Word,Pattern> choices;
    explicit OrientedSide(string name,int actualN=0){
        n=actualN?actualN:(name=="q"||name.starts_with("seven_")?7:6);
        ifstream in(actualN?name:"orient_"+name+".txt");Word f;
        while(in>>f)faces.push_back(f);assert(!faces.empty());
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)triples.push_back((1u<<i)|(1u<<j)|(1u<<k));
        for(Mask t=0;t<(1u<<n);t++)for(int j=0;j<int(triples.size());j++){
            Mask s=triples[j];
            if((s&t)==t)bySubset[t]|=Word(1)<<j;
            for(Mask a=0;a<(1u<<n);a++)if((s&t)==(a&t) && (a&s)==(a&t))forbidden[a][t]|=Word(1)<<j;
        }
    }
    const Pattern& permitted(Word bad){
        auto [where,inserted]=choices.try_emplace(bad);auto& out=where->second;
        if(inserted){
            for(int i=0;i<int(faces.size());i++)if(!(bad&faces[i]))out.push_back(i);
        }
        return out;
    }
};
struct Relative {
    int count=0; Mask support=0;array<Mask,30> named{};array<Mask,18> proj{},outside{};
    void set(const vector<int>& labs,const vector<Mask>& first){
        support=0;count=first.size();named.fill(0);
        for(int i=0;i<int(labs.size());i++){support|=1u<<labs[i];named[labs[i]]=1u<<i;}
        for(int i=0;i<count;i++){
            outside[i]=first[i]&~support;Mask s=0;
            for(Mask a=first[i]&support;a;a&=a-1)s|=named[countr_zero(a)];
            proj[i]=s;
        }
    }
    Word invalid(Mask t,Mask local,const OrientedSide& shape)const{
        Word out=0;
        for(int i=0;i<count;i++)if(!(t&outside[i]))out|=shape.forbidden[proj[i]][local];
        return out;
    }
};
const array<string,4> leftType={"9","10","10","10"};
const array<string,4> rightType={"9","8a","8b","q"};
int main(int argc,char** argv){
    if(argc!=5 && argc!=7 && argc!=8)return 2;
    int sourceDegree=argc==8?stoi(argv[7]):18,threshold=sourceDegree==17?21:19;
    int source=stoi(argv[1]),target=stoi(argv[2]),start=stoi(argv[3]),end=stoi(argv[4]);
    ifstream fs("first_"+to_string(source)+".txt");vector<Mask> first;Mask m;while(fs>>m)first.push_back(m);assert(int(first.size())==sourceDegree);
    OrientedSide A(argc>=7?argv[5]:leftType.at(target)),B(argc>=7?argv[6]:rightType.at(target));
    ifstream inputs("boards_"+to_string(source)+"_"+to_string(B.n)+".txt");
    if(!inputs)return 3;int n,bid=0;long long traces=0,boards=0,nonempty=0,empty=0,open=0,layouts=0;int global=0;
    const int height=A.faces.size(),width=B.faces.size();vector<int> sums(height*width),active;
    while(inputs>>n){
        vector<int> l(A.n),r(B.n);for(auto& i:l)inputs>>i;for(auto& i:r)inputs>>i;
        if(bid++<start)continue;if(bid>end)break;
        Relative a,b;a.set(l,first);b.set(r,first);
        active.clear();
        auto visit=[&](Mask t,Mask la,Mask lb,int k){
            ++traces;
            Word ba=a.invalid(t,la,A);const auto& left=A.permitted(ba);if(left.empty())return;
            Word bb=b.invalid(t,lb,B);const auto& right=B.permitted(bb);if(right.empty())return;
            if(k==0)++empty;else ++nonempty;
            int cap=k==0?1000:k==1?20:k==2?6:k==3?2:1;
            if(k>0&&k<4)for(Mask s:first)cap-=((s&t)==t);
            if(cap<=0)return;
            Word hA=(k>0&&k<4&&!(t&~a.support))?A.bySubset[la]:0;
            Word hB=(k>0&&k<4&&!(t&~b.support))?B.bySubset[lb]:0;
            for(int i:left){int count=cap-popcount(hA&A.faces[i]);if(count<=0)continue;
                auto ptr=sums.data()+i*width;
                for(int j:right){
                    int add=count-popcount(hB&B.faces[j]);if(add<=0)continue;
                    if(ptr[j]==0)active.push_back(i*width+j);
                    ptr[j]+=add;
                }
            }
        };
        auto recurse=[&](auto&& self,Mask t,Mask la,Mask lb,int k,int limit)->void{
            visit(t,la,lb,k);if(k==4)return;
            for(int x=0;x<limit;x++)self(self,t|(1u<<x),la|a.named[x],lb|b.named[x],k+1,x);
        };
        recurse(recurse,0,0,0,0,n);
        for(int cell:active){
            int i=cell/width,j=cell%width,u=sums[cell];sums[cell]=0;global=max(global,u);
            if(u>=threshold){open++;cout<<"open "<<bid-1<<' '<<i<<' '<<j<<' '<<u<<'\n';}
        }
        ++boards;layouts+=height*width;
    }
    cout<<"summary types "<<source<<' '<<target<<" boards "<<boards<<" layouts "<<layouts<<" traces "<<traces<<" retained_board_traces "<<nonempty<<" feasible_empty "<<empty<<" upper_outside "<<global<<" open"<<threshold<<" "<<open<<endl;
}
