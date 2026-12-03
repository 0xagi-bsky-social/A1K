// Direct forced rows and outsider traces for adjacent Q8 leaf anchors of codegree one.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using Mask=uint32_t;
constexpr Mask p=1u<<26, q=1u<<27;
Mask bit(int x){return 1u<<x;}
vector<Mask> near(int leaf, const array<int,4>& w,Mask root,Mask other){
    vector<Mask> star{root|other|3u,root|3u|bit(w[leaf])};
    for(int i=0;i<4;i++)if(i!=leaf)for(int j=i+1;j<4;j++)if(j!=leaf)
        for(int h:{0,1})star.push_back(root|bit(h)|bit(w[i])|bit(w[j]));
    return star;
}
vector<Mask> far(int pattern,const array<int,6>& w,Mask root){
    vector<Mask> rows;
    int i=0;for(int a=0;a<6;a++)for(int b=a+1;b<6;b++)for(int c=b+1;c<6;c++,i++)
        if(pattern&(1<<i))rows.push_back(root|bit(w[a])|bit(w[b])|bit(w[c]));
    assert(rows.size()==10);return rows;
}
using Pair=pair<Mask,Mask>;
bool prohibited(Mask row, const vector<Pair>& tests){
    for(auto [core,xor_mask]:tests)if((row&core)==core && !(row&xor_mask))return true;
    return false;
}
int main(){
    ifstream patterns("orient_10.txt"),boards("leaf_boards.txt");assert(patterns&&boards);
    int mask;vector<int> pats;while(patterns>>mask)pats.push_back(mask);
    assert(pats.size()==12);
    // Explicit canonical P10 in supports.py, on labels 6,...,11.
    vector<Mask> fixed=near(3,{2,3,4,5},p,q);
    for(string e:{"012","015","023","034","045","124","134","135","235","245"})
        fixed.push_back(p|bit(6+e[0]-'0')|bit(6+e[1]-'0')|bit(6+e[2]-'0'));
    vector<Pair> initial;for(int i=0;i<18;i++)for(int j=0;j<i;j++)initial.emplace_back(fixed[i]&fixed[j],fixed[i]^fixed[j]);
    int n,nboards=0,layouts=0,compatible=0,empty=0,upper=0,open=0;long long traces=0;
    while(boards>>n){array<int,4> w;array<int,6> y;for(auto& i:w)boards>>i;for(auto& i:y)boards>>i;
        nboards++;
        for(int leaf=0;leaf<4;leaf++)for(int pat:pats){
            layouts++;
            auto second=near(leaf,w,q,p);auto ext=far(pat,y,q);second.insert(second.end(),ext.begin(),ext.end());assert(second.size()==18&&second[0]==fixed[0]);
            vector<Pair> tests=initial;auto forced=fixed;bool fail=false;
            for(int i=1;i<18;i++){
                Mask row=second[i];if(prohibited(row,tests)){fail=true;break;}
                for(Mask old:forced)tests.emplace_back(old&row,old^row);
                forced.push_back(row);
            }
            if(fail)continue;
            compatible++;
            int outside=0;
            auto scan=[&](auto&& self,Mask t,int k,int next)->void{
                traces++;
                if(!prohibited(t,tests)){
                    if(k==0)empty++;
                    int cost=k==0?1000:k==1?20:k==2?6:k==3?2:1;
                    if(k&&k<4)for(Mask old:forced)cost-=((old&t)==t);
                    outside+=max(0,cost);
                }
                if(k<4)for(int i=next;i<n;i++)self(self,t|bit(i),k+1,i+1);
            };
            scan(scan,0,0,0);upper=max(upper,outside);
            if(outside>=20){open++;cout<<"open "<<nboards-1<<' '<<leaf<<' '<<pat<<' '<<outside<<'\n';}
        }
    }
    cout<<"boards "<<nboards<<" layouts "<<layouts<<" compatible "<<compatible<<" traces "<<traces<<" empty "<<empty<<" outside_upper "<<upper<<" open20 "<<open<<'\n';
}
