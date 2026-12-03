// Root-specific fixed point matching full marked-star tokens to the row table.
// Ground-point and degree multiplicities each bound the same complete choice.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <vector>
using namespace std;using V=vector<int>;using Grade=array<int,10>;
struct Star{int type,grade,w;array<int,16> token{};};
struct Row{int defect;array<int,4> token;};
int main(int argc,char**argv){
    assert(argc==4);int id=stoi(argv[1]);string dir=argv[2],name=argv[3],l;
    ifstream roots(dir+"/token_roots.txt"),f(dir+"/rooted_star_tokens.txt"),g(dir+"/rooted_row_tokens.txt"),pf(dir+"/"+name);assert(roots&&f&&g&&pf);
    map<int,int> groups,atoms;V counts;set<int> pflag;
    auto tok=[&](int t){auto [it,fresh]=atoms.emplace(t,atoms.size()+1);return it->second;};
    Star root{};bool found=false;while(getline(roots,l)){
        istringstream z(l);int i,w;z>>i>>w;if(i!=id)continue;found=true;
        for(int j=0;j<17;j++){int t;z>>t;auto [it,newtype]=groups.emplace(t,groups.size());if(newtype)counts.push_back(0);counts[it->second]++;}
        root.type=groups.size();counts.push_back(1);root.grade=9;root.w=w;
        for(int& t:root.token){z>>t;pflag.insert(t);t=tok(t);}break;
    }assert(found);const int ng=counts.size();
    vector<Star> S;while(getline(f,l)){
        istringstream z(l);int type,d,w;z>>type>>d>>w;if(!groups.count(type))continue;Star s{groups[type],d-7,w};
        for(int k=0;k<d;k++){int t;z>>t;s.token[k]=tok(t);}S.push_back(s);
    }S.push_back(root);const int nAtom=atoms.size()+1;
    vector<Row> R;map<Grade,V> rowSet;array<V,10> starSet;
    for(int i=0;i<int(S.size());i++)starSet[S[i].grade].push_back(i);
    while(getline(g,l)){
        istringstream z(l);Row v;z>>v.defect;Grade h{};bool allowed=true;for(int& a:v.token){
            int t;z>>t;int d=t/(9*512);h[d-7]++;if(!atoms.count(t)||(d==16&&!pflag.count(t)))allowed=false;else a=atoms[t];
        }if(allowed){rowSet[h].push_back(R.size());R.push_back(v);}
    }
    int total=0,open=0;cout<<"root "<<id<<" input marked stars "<<S.size()<<" rows "<<R.size()<<" types "<<ng<<" tokens "<<nAtom<<endl;
    string prefix=dir+"/marked_profiles_"+to_string(id);ofstream out(prefix+".out");assert(out);
    while(getline(pf,l)){
        ++total;istringstream z(l);Grade P{};for(int& a:P)assert(z>>a);assert(P[9]==1);
        V s,r;
        for(int d=0;d<10;d++)if(P[d])s.insert(s.end(),starSet[d].begin(),starSet[d].end());
        for(auto& [h,col]:rowSet){bool good=true;for(int d=0;d<10;d++)if(h[d]>P[d])good=false;if(good)r.insert(r.end(),col.begin(),col.end());}
        V cost(S.size()),upperC(ng);Grade upperD;bool eliminated=false;int it=0;
        while(!s.empty()&&!r.empty()){
            int sz=s.size(),rz=r.size();it++;upperD.fill(-100000);fill(upperC.begin(),upperC.end(),-100000);
            for(int i:s){auto& x=S[i];upperD[x.grade]=max(upperD[x.grade],x.w);upperC[x.type]=max(upperC[x.type],x.w);}
            int ud=0,uc=0;for(int d=0;d<10;d++)ud+=P[d]*upperD[d];for(int c=0;c<ng;c++)uc+=counts[c]*upperC[c];
            int up=min(uc,ud);if(up<12228){eliminated=true;break;}
            int delta=(up-12210)/6;if(!(delta%2))--delta;
            erase_if(s,[&](int i){auto& x=S[i];return min(ud-upperD[x.grade],uc-upperC[x.type])+x.w<12228;});
            vector<char> active(nAtom);for(int i:s)for(int t:S[i].token)active[t]=1;
            erase_if(r,[&](int i){auto& x=R[i];return x.defect>delta||any_of(x.token.begin(),x.token.end(),[&](int t){return !active[t];});});
            if(r.empty())break;
            V floor(nAtom,800);floor[0]=0;for(int i:r)for(int t:R[i].token)floor[t]=min(floor[t],R[i].defect);
            for(int i:s){int v=0;for(int t:S[i].token)v+=floor[t];cost[i]=v;}
            erase_if(s,[&](int i){return cost[i]>delta;});
            upperD.fill(-100000);fill(upperC.begin(),upperC.end(),-100000);
            for(int i:s){auto& x=S[i];int w=2*x.w-3*cost[i];upperD[x.grade]=max(upperD[x.grade],w);upperC[x.type]=max(upperC[x.type],w);}
            ud=uc=0;for(int d=0;d<10;d++)ud+=P[d]*upperD[d];for(int c=0;c<ng;c++)uc+=counts[c]*upperC[c];
            if(min(ud,uc)<24420){eliminated=true;break;}
            erase_if(s,[&](int i){auto& x=S[i];return min(ud-upperD[x.grade],uc-upperC[x.type])+2*x.w-3*cost[i]<24420;});
            if(int(s.size())==sz&&int(r.size())==rz)break;
        }
        if(!eliminated&&!s.empty()&&!r.empty()){open++;for(int v:P)out<<v<<' ';out<<s.size()<<' '<<r.size()<<' '<<it<<endl;}
        if(total%500==0)cerr<<id<<" examined "<<total<<" open "<<open<<endl;
    }
    cout<<"result "<<id<<" examined "<<total<<" open "<<open<<endl;
}
