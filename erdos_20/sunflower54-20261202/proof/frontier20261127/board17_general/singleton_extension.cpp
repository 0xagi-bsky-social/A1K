// Extend all three singleton cells by their required intersecting disjoint neighborhood.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>
#include <map>
using namespace std;using V=vector<int>;using Bits=bitset<80>;
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
V values(string s){replace(s.begin(),s.end(),',',' ');istringstream in(s);V a;int n;while(in>>n)a.push_back(n);return a;}
struct Instance{
    int h;array<V,3> cells;V all,original,allowed,freq;array<int,15> cap{};
    Bits hit[31],at[15],compatible[80],triples[80][80];int demand[31]{};
    long long nodes=0;V found,chosen;int stage=0;
    bool initialize(){
        cap.fill(14);all.clear();int idx=0;
        for(int c=0;c<3;c++)for(int t:cells[c]){
            int baseline=0;for(int d=0;d<3;d++)if(d!=c)for(int r:cells[d])baseline+=!(r&t);
            demand[idx++]=max(0,h+baseline-20);all.push_back(t);
            for(int r=t;r;r&=r-1)cap[countr_zero(unsigned(r))]--;
        }
        for(int& c:cap)c=min(c,11);
        for(int z:original){
            int misses=1;for(int t:all)misses+=!(z&t);bool ok=misses<=20;
            for(int w=z;w;w&=w-1)ok&=cap[countr_zero(unsigned(w))]>0;
            if(ok)allowed.push_back(z);
        }
        if((int)allowed.size()<h){stage=1;return false;}
        for(int j=0;j<(int)allowed.size();j++){
            int r=allowed[j];for(int w=r;w;w&=w-1)at[countr_zero(unsigned(w))].set(j);
            for(int p=0;p<(int)all.size();p++)if(r&all[p])hit[p].set(j);
            for(int i=0;i<j;i++){
                int q=allowed[i];if(!(q&r))continue;bool good=true;for(int t:all)if(sf(q,r,t)){good=false;break;}
                if(good){compatible[i].set(j);compatible[j].set(i);}
            }
        }
        Bits live;for(int i=0;i<(int)allowed.size();i++)live.set(i);
        while(true){auto old=live;
            for(auto i=live._Find_first();i<80;i=live._Find_next(i))if(int((live&compatible[i]).count())<h-1)live.reset(i);
            if(old==live)break;
        }
        if((int)live.count()<h){stage=2;return false;}
        for(int p=0;p<(int)all.size();p++)if(int((live&hit[p]).count())<demand[p]){stage=3;return false;}
        for(int i=0;i<(int)allowed.size();i++)for(int j=0;j<i;j++)if(compatible[i][j])
            for(auto k=(compatible[i]&compatible[j])._Find_first();k<80;k=(compatible[i]&compatible[j])._Find_next(k))
                if(sf(allowed[i],allowed[j],allowed[k]))triples[i][j].set(k);
        for(int i=0;i<(int)allowed.size();i++)for(int j=0;j<i;j++)triples[j][i]=triples[i][j];
        stage=4;V active(all.size());return search(live,active);
    }
    bool search(Bits live,V& covered){
        ++nodes;int need=h-chosen.size();if(!need){for(int i=0;i<(int)all.size();i++)if(covered[i]<demand[i])return false;found=chosen;return true;}
        if(int(live.count())<need)return false;
        for(int a=0;a<(int)all.size();a++)if(covered[a]+min(need,int((live&hit[a]).count()))<demand[a])return false;
        // This greedy proper coloring of the compatibility graph bounds the clique size.
        V order,colors;Bits left=live;
        for(int k=1;left.any();k++){Bits block=left;while(block.any()){
            int i=block._Find_first();block.reset(i);left.reset(i);block&=~compatible[i];order.push_back(i);colors.push_back(k);}}
        for(int k=int(order.size())-1;k>=0;k--){if(colors[k]<need)return false;int i=order[k];live.reset(i);
            Bits next=live&compatible[i];for(int j:chosen)next&=~triples[i][j];
            int r=allowed[i];bool ok=true;for(int w=r;w;w&=w-1){int v=countr_zero(unsigned(w));if(--cap[v]<0)ok=false;if(cap[v]==0)next&=~at[v];}
            for(int a=0;a<(int)all.size();a++)covered[a]+=bool(all[a]&r);
            chosen.push_back(i);bool success=ok&&search(next,covered);chosen.pop_back();
            for(int a=0;a<(int)all.size();a++)covered[a]-=bool(all[a]&r);
            for(int w=r;w;w&=w-1)++cap[countr_zero(unsigned(w))];
            if(success)return true;
        }
        return false;
    }
};
int main(int ac,char**av){const string tag=av[1];int h=stoi(av[2]);ifstream in("singleton_cores_"+tag+".txt");if(!in)return 2;ofstream out("singleton_ext_"+tag+".txt");string l;
    array<int,6>stat{};long long tot=0;int no=0;
    while(getline(in,l)){istringstream s(l);string a,b,c,d;s>>a>>b>>c>>d;Instance x;x.h=h;x.cells={values(a),values(b),values(c)};x.original=values(d);
        if(x.initialize()){stat[5]++;out<<no;for(int i:x.found)out<<' '<<x.allowed[i];out<<'\n';}
        else ++stat[x.stage];tot+=x.nodes;no++;
    }
    cout<<"placements "<<no<<" disjoint-neighborhood size "<<h<<" intersections-checked branch nodes "<<tot<<" stages";for(int v:stat)cout<<' '<<v;cout<<endl;
}
