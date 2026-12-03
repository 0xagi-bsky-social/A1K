// All Pasch wings on six labels via perfect matchings and binary parity.
#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <vector>
using namespace std;
using Family=vector<unsigned>;
using Wings=vector<Family>;
Wings parityWing(unsigned support,unsigned q){
    Family labels;for(unsigned a=support;a;a&=a-1)labels.push_back(a&-a);
    Wings out;
    for(int j=1;j<6;j++){
        Family rest;for(int k=1;k<6;k++)if(k!=j)rest.push_back(labels[k]);
        for(int b=1;b<4;b++){
            Family end;for(int k=1;k<4;k++)if(k!=b)end.push_back(rest[k]);
            for(int parity=0;parity<2;parity++){
                array<array<unsigned,2>,3> x={{{labels[0],labels[j]},{rest[0],rest[b]},{end[0],end[1]}}};Family w;
                for(unsigned t=0;t<8;t++)if((popcount(t)&1)==parity)w.push_back(q|x[0][t&1]|x[1][(t>>1)&1]|x[2][(t>>2)&1]);
                sort(w.begin(),w.end());out.push_back(w);
            }
        }
    }
    return out;
}
bool extend(Family& f,const Family& ext){
    for(auto b:ext){
        if(find(f.begin(),f.end(),b)!=f.end())continue;
        for(unsigned i=0;i<f.size();i++){unsigned x=b&f[i];if(popcount(x)>2)return false;
            for(unsigned j=0;j<i;j++)if((b&f[j])==x&&(f[i]&f[j])==x)return false;}
        f.push_back(b);
    }return true;
}
unsigned image(unsigned r,const vector<int>& s){
    unsigned q=0;for(int i=0;r;r>>=1,i++)if(r&1)q|=1u<<s[i];return q;
}
int main(){
    ifstream gfile("pairs19.in"),fin("pairs19.log");Family root,through;
    for(int i=0;i<8;i++){unsigned r;gfile>>r;root.push_back(r);if(r&2)through.push_back(r);}
    int k;gfile>>k;vector<vector<int>> gs(k,vector<int>(19));
    for(auto& p:gs)for(int&x:p)gfile>>x;
    set<Family> expansion;string line;unsigned cases=0;
    while(getline(fin,line)){istringstream is(line);unsigned a,b,d,r;string word;is>>a>>b>>d>>word;
        Family start;while(is>>r)start.push_back(r);if(!expansion.insert(start).second)return 2;
        vector<Family> frontier={start};cases++;
        while(!frontier.empty()){auto from=std::move(frontier.back());frontier.pop_back();
            for(auto& p:gs){Family to;for(auto m:from)to.push_back(image(m,p));sort(to.begin(),to.end());
                if(expansion.insert(to).second)frontier.push_back(std::move(to));}
        }
    }
    size_t count=0,first=0;unsigned full=(1u<<19)-1;
    for(unsigned s=1;s<=full;s++){
        if((s&2)||popcount(s)!=6||((through[0]|through[1])&~(s|2u)))continue;
        for(auto& wing:parityWing(s,2)){
            if(!includes(wing.begin(),wing.end(),through.begin(),through.end()))continue;
            Family f=root;if(!extend(f,wing))continue;first++;
            unsigned remaining=full^s^2;
            for(unsigned t=remaining;t;t=(t-1)&remaining)if(popcount(t)==6){
                for(auto& second:parityWing(t,2)){
                    Family ext=f;if(!extend(ext,second))continue;
                    Family star=wing;star.insert(star.end(),second.begin(),second.end());sort(star.begin(),star.end());
                    if(expansion.erase(star)!=1)return 3;count++;
                }
            }
        }
    }
    cout<<"representatives "<<cases<<" first wings "<<first<<" full stars "<<count<<" unmatched "<<expansion.size()<<"\n";
    return !expansion.empty();
}
