#define main search_main
#include "order55.cpp"
#undef main

int main(int argc,char** argv) {
    if(argc!=3)return 2;
    ifstream in(argv[1]);ofstream out(argv[2]);assert(in&&out);
    std::string line;
    std::map<int,std::map<std::pair<int,int>,long double>> cost;
    vector<Template> roots;
    while(getline(in,line)){
        istringstream row(line);Template h;row>>h.d;if(h.d<11 || h.d>16)continue;
        int z,used=0;while(row>>z){h.f.push_back(z);used|=z;}h.span=bit_width(unsigned(used));
        if(h.span>=18)continue;
        h.roles=representatives(h);if(h.d==16){roots.push_back(h);continue;}
        int w=DonorSelection::weight(h);
        for(int u:h.roles)if(secondaryCompatible(h.f,u)){
            int k=DonorSelection::graphKind(h.f,u),support=0;for(int r:h.f)if(r>>u&1)support|=r^(1<<u);
            int n=pop(support);long double objects=1;for(int j=0;j<h.span-1-n;++j)objects*=16-n-j;
            cost[k][{h.d,w}]+=objects;
        }
    }
    for(int id=0;id<int(roots.size());++id){
        auto const& h=roots[id];
        out<<id<<" orbit";for(int i:h.orbit)out<<' '<<i;out<<'\n';
        for(int i:h.roles)for(auto const& [g,c]:cost[DonorSelection::graphKind(h.f,i)])
            out<<id<<' '<<i<<' '<<g.first<<' '<<g.second<<' '<<c<<'\n';
    }
}
