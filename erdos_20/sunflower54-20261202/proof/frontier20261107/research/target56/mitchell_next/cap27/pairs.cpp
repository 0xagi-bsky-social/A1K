#include "pair_search.hpp"
int main(int argc,char**argv){
    v=stoi(argv[1]);if(v>19)abort();CAP=v<=16?8:9;limit=stoull(argv[2]);root.clear();Mask x;for(int j=0;j<8;j++){cin>>x;root.push_back(x);}pcenter=0;
    Group gg;int n;cin>>n;
    for(int j=0;j<n;j++){vector<int> g(v);for(int& y:g)cin>>y;gg.push_back(g);}
    auto boards=linkAt(1);set<Rows> seen;unsigned reps=0,open=0,yes=0;unsigned long long allnodes=0;
    for(const Rows& s:boards){
        if(seen.count(s))continue;
        vector<Rows> queue={s};seen.insert(s);
        while(!queue.empty()){
            Rows from=std::move(queue.back());queue.pop_back();
            for(auto& g:gg){Rows to=rename(from,g);
                if(seen.insert(to).second)queue.push_back(std::move(to));}
        }
        ++reps;
        Rows h=root;for(Mask r:s)if(find(h.begin(),h.end(),r)==h.end())h.push_back(r);
        Rows pool;for(Mask t=1;t<(1u<<v);t++)if(!(t&3)&&popcount(t)==4&&valid(h,t))pool.push_back(t);
        nodes=0;budget=false;bool exists=search(h,pool);allnodes+=nodes;
        if(exists)++yes;if(budget)++open;
        cout<<reps<<" "<<pool.size()<<" "<<nodes<<" "<<(exists?"found":budget?"open":"excluded");
        for(Mask r:s)cout<<" "<<r;cout<<"\n";
        if(exists){cout<<"family";for(Mask r:solution)cout<<" "<<r;cout<<"\n";}
        cout.flush();
    }
    cerr<<"stars "<<boards.size()<<" covered "<<seen.size()<<" representatives "<<reps<<" open "<<open<<" examples "<<yes<<" nodes "<<allnodes<<"\n";
}
