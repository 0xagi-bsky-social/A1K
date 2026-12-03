#include "pair_search.hpp"
vector<Rows> wings(Mask allowed,int q){
    vector<Rows> all;
    for(Mask s=allowed;s;s=(s-1)&allowed){
        if(popcount(s)!=6)continue;
        array<int,6> ids;auto e=pts(s);copy(e.begin(),e.end(),ids.begin());
        do{
            Rows f;for(auto a:tetra(ids))f.push_back((1u<<q)|(1u<<a[0])|(1u<<a[1])|(1u<<a[2]));
            if(is_sorted(f.begin(),f.end()))all.push_back(f);
        }while(next_permutation(ids.begin(),ids.end()));
    }
    return all;
}
bool eligible(Rows& chosen,const Rows& news){
    for(Mask x:news){
        if(!valid(chosen,x))return false;
        chosen.push_back(x);
    }
    return true;
}
bool lowCuts(Rows const& h,Mask noncenters){
    int upper=0;
    for(int k=0;k<v;k++){
        Rows ls;
        for(Mask t:h)if(t>>k&1)ls.push_back(t^(1u<<k));
        int hi=(noncenters>>k&1)?7:8;
        for(unsigned i=0;i<ls.size();i++)for(unsigned j=0;j<i;j++)for(unsigned l=0;l<j;l++)
            if(bool(ls[i]&ls[j])+bool(ls[i]&ls[l])+bool(ls[j]&ls[l])==2)hi=6;
        upper+=hi;
    }
    return upper>=112;
}
int main(int argc,char**argv){
    v=16;CAP=8;int q=13;limit=stoull(argv[1]);
    root.clear();Mask x;for(int j=0;j<8;j++){cin>>x;root.push_back(x);}
    Group gg;int n;cin>>n;for(int j=0;j<n;j++){vector<int>g(v);for(int& y:g)cin>>y;gg.push_back(g);}
    Mask centers=1|(1u<<q),allowed=((1u<<v)-1)^centers;
    vector<Rows> left=wings(allowed,q);set<Rows> visited;unsigned aidx=0,checked=0,passing=0,open=0,yes=0;unsigned long long total=0;
    for(auto& w:left){
        if(visited.count(w))continue;
        vector<Rows> fringe={w};visited.insert(w);
        while(!fringe.empty()){Rows a=std::move(fringe.back());fringe.pop_back();for(auto& g:gg){Rows t=rename(a,g);if(visited.insert(t).second)fringe.push_back(std::move(t));}}
        ++aidx; Rows base=root;if(!eligible(base,w))continue;
        Mask used=0;for(Mask r:w)used|=r;
        auto second=wings(allowed&~used,q);
        for(auto& o:second){
            ++checked;Rows fixed=base;if(!eligible(fixed,o))continue;
            Mask labels=0;for(Mask r:fixed)labels|=r;
            if(!lowCuts(fixed,labels^centers)||!meet_score(fixed,v,28))continue;
            ++passing;Rows pool;for(Mask r=1;r<(1u<<v);++r)if(!(r&centers)&&popcount(r)==4&&valid(fixed,r))pool.push_back(r);
            nodes=0;budget=false;bool ex=search(fixed,pool);total+=nodes;if(ex)++yes;if(budget)++open;
            if(ex||budget){cout<<aidx<<" "<<(ex?"found":"open");for(Mask r:w)cout<<" "<<r;for(Mask r:o)cout<<" "<<r;cout<<"\n";cout.flush();}
        }
        if(aidx%10==0){cerr<<"wing "<<aidx<<" second "<<checked<<" viable "<<passing<<" open "<<open<<" found "<<yes<<" nodes "<<total<<"\n";cerr.flush();}
    }
    cerr<<"all wings "<<left.size()<<" covered "<<visited.size()<<" representatives "<<aidx<<" second "<<checked<<" viable "<<passing<<" open "<<open<<" found "<<yes<<" nodes "<<total<<"\n";
}
