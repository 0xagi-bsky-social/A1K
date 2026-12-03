// Pure integer replay of the complete-support dual on every surviving physical column.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <filesystem>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Int=int64_t;
using Row=array<uint16_t,4>;
struct Token{int d=0,tr=0,u=0,B=0;};
struct Star{int d,w;vector<int> ts;};
int main(int argc,char** argv){
    if(argc<5||argc>9)return 2;
    ifstream tokens(argv[1]),starfile(argv[2]),raw(argv[3],ios::binary),price(argv[4]);
    assert(tokens&&starfile&&raw&&price);
    int N,M,cut,priv,S,strength,len;Int scale;
    price>>N>>M>>cut>>priv>>S>>strength>>scale>>len;
    vector<Int> y(len);for(auto& a:y){assert(price>>a);assert(abs(a)<=30*scale);}
    vector<Token> T;int d,a,b,c;
    while(tokens>>d>>a>>b>>c){Token t;t.d=d;t.tr=a/4+b/4+c/4;t.u=d-1-t.tr-a%4-b%4-c%4;t.B=3*(d+t.u)-t.tr;T.push_back(t);}
    int m2=((N==56&&(strength||M!=17))||(N==55&&M==14))?0:(N==56?1:S);
    bool cellBounds=strength>=40&&strength<=60;
    if(strength==57||strength==58)assert(N==55&&M==(strength==57?15:16)&&S==19);
    if(strength==59||strength==60)assert(N==56&&M==(strength==59?15:16)&&S==18);
    bool second14=strength==42||strength==44||strength==46||strength==48||strength==50||strength==52||strength==54||strength==56;
    if(strength==4||strength==5||cellBounds)m2=0;
    vector<array<int,4>> bad;
    if(cellBounds){
        auto dir=filesystem::path(argv[3]).parent_path().parent_path();
        ifstream inp(strength>=45?dir/"structure"/"opposite_pair_cases.txt":dir/"support26"/"trace_exclusions_62.txt");assert(inp);
        array<int,4> test;string name;
        while(inp>>test[0]>>test[1]>>test[2]>>test[3]>>name)bad.push_back(test);
        assert(!bad.empty());
    }
    auto degreeOK=[&](int v){
        return !((strength==59||strength==60)&&v<8)&&!((strength==57||strength==58)&&v<7)&&v<=M&&(v!=1||priv)&&(v!=2||m2)&&!(16<=v&&v<M)&&!(M==18&&v==15)
            &&!(N==56&&M==14&&v<(strength?6:5))
            &&!((strength==4||strength==5)&&v<N-52)
            &&!(strength==5&&(M==14||M==15)&&v<N-(M==14?49:51))
            &&!(cellBounds&&v<N-(M==14?49:51))
            &&!(strength>=43&&N==56&&M==14&&v<8)
            &&!(second14&&(v<N-50||v==15))
            &&!(strength>=47&&(v<(N==56?6:4)||(second14&&v<N-49)))
            &&!(strength>=49&&v<N-50)
            &&!(strength>=53&&(v<N-49||(second14&&v<N-48)));
    };
    vector<Star> stars;string line;
    while(getline(starfile,line)){
        istringstream in(line);int d,span,w;in>>d>>span>>w;
        if(!degreeOK(d)||span>=S)continue;
        Star s{d,w,{}};int z;while(in>>z)s.ts.push_back(z);
        assert(int(s.ts.size())==d);stars.push_back(move(s));
    }
    vector<Row> rows;Row r;
    static_assert(sizeof(r)==8);
    while(raw.read(reinterpret_cast<char*>(r.data()),sizeof(r))){
        int hi=0,n2=0,privs=0,tr=0,sc=0;array<int,4> us{};bool ok=true;
        for(int k=0;k<4;k++){auto t=T.at(r[k]);ok&=degreeOK(t.d);hi+=t.d>=16;n2+=t.d==2;privs+=t.d==1;tr+=t.tr;sc+=t.B;us[k]=t.u;}
        if(!ok||hi>1||n2>m2||(privs&&!tr))continue;
        sort(us.begin(),us.end());assert(sc%6==0);
        int g=N+1-sc/6,result=2*g+us[1]+us[2]+us[3];
        if(result>((N==56&&M==14)?64:66))continue;
        if(cellBounds){
            if(result>62||us[1]>=9)continue;
            if(strength>=41&&us[2]>=9)continue;
            if(strength>=43){
                if(us[2]+us[3]>17)continue;
                bool pairOK=true;
                for(int i=0;i<4;i++)for(int j=0;j<i;j++)pairOK&=T[r[i]].d+T[r[j]].d>=N-(strength>=45?38:39);
                if(!pairOK)continue;
                if(strength>=45&&M==17&&hi){
                    bool ok=true;for(auto j:r)if(T[j].d!=17&&T[j].u>=9)ok=false;
                    if(!ok)continue;
                }
            }
            if(strength>=47){
                if(result>61||us[2]+us[3]>16||(us[3]>=9&&us[2]>=8))continue;
                if(M==17&&any_of(r.begin(),r.end(),[&](int t){return T[t].d!=17&&T[t].u>=9;}))continue;
            }
            if(strength>=51){
                if(result>60||us[2]>=8)continue;
                bool ok=true;
                if(N==56||M<=15)
                    for(int i=0;i<4;i++)for(int j=0;j<i;j++)ok&=T[r[i]].d+T[r[j]].d>=N-37;
                if(!ok)continue;
            }
            if(strength>=53&&g==19&&((us[3]>=8&&us[2]>=7&&us[1]>=7)||(us[3]>=10&&us[2]>=6&&us[1]>=6)))continue;
            if(strength>=55&&g==19&&us[3]>=9&&us[2]>=7&&us[1]>=6)continue;
            bool reject=false;
            for(auto [a,b,c,h]:bad)if(g==h&&us[3]>=a&&us[2]>=b&&us[1]>=c)reject=true;
            if(reject)continue;
        }else if(strength==30){
            if(us[1]>=9)continue;
            if(result>63&&!(g==20&&us[1]==8&&us[3]==8))continue;
        }else if(strength>=2&&result>67-strength)continue;
        if((strength==4||strength==5)&&us[1]>=9)continue;
        if(strength==1&&result==66&&!(g==20&&us[1]==7&&us[2]==9&&us[3]==10))continue;
        rows.push_back(r);
    }
    vector<bool> avail;
    for(;;){
        vector<bool> inrow(T.size());for(auto& t:rows)for(auto j:t)inrow[j]=true;
        erase_if(stars,[&](auto& s){return any_of(s.ts.begin(),s.ts.end(),[&](int j){return !inrow[j];});});
        avail.assign(T.size(),false);for(auto& s:stars)for(auto j:s.ts)avail[j]=true;
        auto removed=erase_if(rows,[&](auto& r){return any_of(r.begin(),r.end(),[&](int j){return !avail[j];});});
        if(!removed)break;
    }
    int next=1,eq=0;vector<int> ids(T.size());
    for(bool low:{true,false}){
        for(int t=0;t<int(T.size());t++)if(avail[t]&&((T[t].d<=cut)==low))ids[t]=next++;
        if(low)eq=next;
    }
    int P=next,H=P+1,D=P+2,W=P+3,X=P+4,C=P+5;assert(C+1==len);
    if(argc==7){
        ofstream tk(argv[5]),rt(argv[6]);assert(tk&&rt);
        for(int t=0;t<int(T.size());++t)if(avail[t])tk<<t<<' '<<ids[t]<<' '<<y[ids[t]]<<'\n';
        for(auto r:rows)if(any_of(r.begin(),r.end(),[&](int j){return T[j].d<=cut;}))
            rt<<r[0]<<' '<<r[1]<<' '<<r[2]<<' '<<r[3]<<'\n';
    }
    for(int j=eq;j<len;j++)assert(y[j]>=0);
    int floor=6*(N+1-20),moment=(N==55?11952:12492);
    if(argc>=8){
        assert(string(argv[5])==(argc==8?"full":"tight"));ifstream all(argv[6]);assert(all);Int W,H;
        assert(all>>W>>H);assert(W>=0&&W<=10*scale&&abs(H)<=100*scale&&(M>=16||H<=0));
        vector<Int> z(T.size());for(auto& v:z){assert(all>>v);assert(abs(v)<=1000*scale);}
        Int rs=-1000000*scale,ss=0;
        for(auto& r:rows){
            Int sum=0;for(int t:r)sum+=z[t];rs=max(rs,sum);
        }
        for(auto& s:stars){
            Int sum=s.w*W+scale-(s.d==M?H:0);for(int t:s.ts)sum-=z[t];ss=max(ss,sum);
        }
        Int upper=N*rs+H-moment*W+S*ss;
        if(argc==9){
            int target=stoi(argv[7]);assert(target==S&&M>=16);
            auto starval=[&](const Star& p){
                Int a=scale+p.w*W-(p.d==M?H:0);for(int j:p.ts)a-=z[j];return a;
            };
            auto rowval=[&](const Row& r){Int b=0;for(int t:r)b+=z[t];return b;};
            for(;;){
                assert(!rows.empty()&&!stars.empty());
                Int a=starval(stars.front()),b=rowval(rows.front());
                for(auto& p:stars)a=max(a,starval(p));for(auto& r:rows)b=max(b,rowval(r));
                Int gap=H-moment*W+target*a+N*b-target*scale;
                if(gap<0){cout<<"closed by exact negative support gap "<<gap<<endl;return 0;}
                auto ns=stars.size(),nr=rows.size();
                erase_if(stars,[&](auto& p){return a-starval(p)>gap;});
                erase_if(rows,[&](auto& r){return b-rowval(r)>gap;});
                vector<bool> has(T.size());for(auto& p:stars)for(int t:p.ts)has[t]=true;
                erase_if(rows,[&](auto& r){return any_of(r.begin(),r.end(),[&](int t){return !has[t];});});
                fill(has.begin(),has.end(),false);for(auto& r:rows)for(int t:r)has[t]=true;
                erase_if(stars,[&](auto& p){return any_of(p.ts.begin(),p.ts.end(),[&](int t){return !has[t];});});
                if(ns==stars.size()&&nr==rows.size())break;
            }
            vector<bool> has(T.size());for(auto& r:rows)for(int t:r)has[t]=true;
            ifstream proof(argv[8]);assert(proof);vector<Int> v(T.size());Int k,tot,hi,mom;
            for(int j=0;j<int(v.size());j++)if(has[j]){assert(proof>>v[j]);assert(abs(v[j])<=10000001);}
            assert(proof>>k>>tot>>hi>>mom);assert(mom>=0);
            assert(max({abs(k),abs(tot),abs(hi),abs(mom)})<=10000001);
            Int a=0,b=0;
            for(auto& p:stars){Int value=k+(p.d==M?hi:0)-p.w*mom;for(int j:p.ts)value+=v[j];a=min(a,value);}
            for(auto& r:rows){Int value=tot;for(int j:r)value-=v[j];b=min(b,value);}
            Int bound=target*k+N*tot+hi-moment*mom-target*a-N*b;assert(bound<0);
            cout<<"closed target "<<target<<" with "<<stars.size()<<" physical stars and "<<rows.size()
                <<" rows, exact integer upper "<<bound<<" (<0)"<<endl;return 0;
        }
        assert(upper==stoll(argv[7]));
        cout<<"full degree "<<M<<" rows "<<N<<" support cap "<<S<<" physical links "
            <<stars.size()<<" exact row types "<<rows.size()<<" row price "<<rs<<" star residual "
            <<ss<<" upper numerator "<<upper<<" floor "<<upper/scale<<endl;
        return 0;
    }
    Int tot=4*N*y[0]+priv*y[P]+y[H]+m2*y[D]-moment*y[W]-N*floor*y[X]+N*y[C];
    Int starPeak=0,rowPeak=0;
    for(auto& s:stars){
        Int pay=s.d*y[0]+(s.d==1)*y[P]+(s.d>=16)*y[H]+(s.d==2)*y[D]-s.w*(y[W]+y[X]);
        for(int j:s.ts)pay+=(s.d<=cut?1:-1)*y[ids[j]];
        starPeak=max(starPeak,scale-pay);
    }
    int lowRows=0;
    for(auto& r:rows){
        if(none_of(r.begin(),r.end(),[&](int j){return T[j].d<=cut;}))continue;
        lowRows++;Int pay=y[C]-floor*y[X];
        for(int j:r)pay+=T[j].B*y[X]+(T[j].d>cut?1:-1)*y[ids[j]];
        rowPeak=max(rowPeak,-pay);
    }
    Int upper=tot+S*starPeak+N*rowPeak;
    cout<<N<<' '<<M<<' '<<cut<<' '<<priv<<' '<<S<<' '<<strength<<" rows "<<rows.size()
        <<" low "<<lowRows<<" residuals "<<starPeak<<' '<<rowPeak<<" upper "<<upper<<'/'<<scale
        <<" floor "<<upper/scale<<endl;
    if(argc==6){
        ofstream out(argv[5]);assert(out);
        const Int neg=-Int(1e15);
        vector<Int> rates={-y[W],-y[W]/2,0,scale/400,scale/160,scale/80,scale/32,scale/16};
        vector<Int> extras={-y[X],-y[X]/2,0,scale/400,scale/80,scale/32};
        for(Int rate:rates)for(Int extra:extras){
            array<Int,21> st,ro;st.fill(neg);ro.fill(neg);
            for(auto& s:stars){
                Int pay=s.d*y[0]+(s.d==1)*y[P]+(s.d>=16)*y[H]+(s.d==2)*y[D]-s.w*(y[W]+rate+y[X]+extra);
                for(int j:s.ts)pay+=(s.d<=cut?1:-1)*y[ids[j]];
                st[s.d]=max(st[s.d],scale-pay);
            }
            for(auto& q:rows){
                int low=0;Int pay=y[C]-floor*(y[X]+extra);
                for(int j:q){
                    if(T[j].d<=cut){assert(!low);low=T[j].d;}
                    pay+=T[j].B*(y[X]+extra)+(T[j].d>cut?1:-1)*y[ids[j]];
                }
                if(low)ro[low]=max(ro[low],-pay);
            }
            out<<tot-moment*rate-N*floor*extra;
            for(int k=1;k<=M;k++){
                Int tariff=st[k];
                if(k<=cut){if(ro[k]==neg)tariff=neg;else tariff+=k*ro[k];}
                out<<' '<<tariff;
            }
            out<<'\n';
        }
    }
}
