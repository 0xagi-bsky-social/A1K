// Every 7-link is obtained by deleting one member from a geometric 8-link.
// The deleted row need not be compatible with the fixed star.
#define main parity_main
#include "parity_boards.cpp"
#undef main
int main(int argc,char**argv){
    int v=stoi(argv[1]);ifstream gfile(string("pairs")+argv[1]+".in");Family root,through;
    for(int i=0;i<8;i++){unsigned r;gfile>>r;root.push_back(r);if(r&2)through.push_back(r);}
    sort(through.begin(),through.end());
    int k;gfile>>k;vector<vector<int>>gs(k,vector<int>(v));for(auto& g:gs)for(int& u:g)gfile>>u;
    set<Family> seen;unsigned boards=0,first=0;unsigned full=(1u<<v)-1;
    for(unsigned s=1;s<=full;s++){
        if((s&2)||popcount(s)!=6||((through[0]|through[1])&~(s|2u)))continue;
        for(auto& wing:parityWing(s,2)){
            if(!includes(wing.begin(),wing.end(),through.begin(),through.end()))continue;first++;
            unsigned remaining=full^s^2;
            for(unsigned t=remaining;t;t=(t-1)&remaining)if(popcount(t)==6){
                for(auto& second:parityWing(t,2)){
                    Family both=wing;both.insert(both.end(),second.begin(),second.end());
                    for(unsigned omit=0;omit<both.size();omit++){
                        if(find(through.begin(),through.end(),both[omit])!=through.end())continue;
                        Family seven=both;seven.erase(seven.begin()+omit);sort(seven.begin(),seven.end());
                        if(seen.count(seven))continue;
                        Family fixed=root;if(!extend(fixed,seven))continue;
                        vector<Family> fringe={seven};seen.insert(seven);
                        while(!fringe.empty()){Family f=std::move(fringe.back());fringe.pop_back();for(auto&g:gs){Family out;for(auto r:f)out.push_back(image(r,g));sort(out.begin(),out.end());
                            if(seen.insert(out).second)fringe.push_back(std::move(out));}}
                        ++boards;cout<<boards<<" 0 0 board";for(auto r:seven)cout<<" "<<r;cout<<"\n";cout.flush();
                    }
                }
            }
        }
    }
    cerr<<"first wings "<<first<<" boards "<<seen.size()<<" orbits "<<boards<<"\n";
}
