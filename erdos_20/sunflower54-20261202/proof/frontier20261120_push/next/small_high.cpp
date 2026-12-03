// Two complete high point stars on the thirteen-label board, independent of N=57 reductions.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int pc(int x){return popcount(unsigned(x));}
bool sf(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
vector<int> positions(int m){vector<int> a;for(;m;m&=m-1)a.push_back(countr_zero(unsigned(m)));return a;}
using Mask=bitset<330>;
struct Arm{vector<int> rows;Mask ok;};
using Types=array<vector<vector<int>>,11>;
Types six(){
    Types out;vector<int> pool,stack;for(int t=0;t<64;t++)if(pc(t)==3)pool.push_back(t);
    auto rec=[&](auto&& self,int start)->void{
        int n=stack.size();if(n>=7)out[n].push_back(stack);if(n==10)return;
        for(int i=start;i<int(pool.size());i++){
            int x=pool[i];bool ok=true;
            for(int j=0;j<n;j++){
                if(!(x&stack[j]))ok=false;
                for(int k=0;k<j;k++)if(sf(x,stack[j],stack[k]))ok=false;
            }
            if(ok){stack.push_back(x);self(self,i+1);stack.pop_back();}
        }
    };rec(rec,0);return out;
}
int classes(const vector<int>& f,const vector<int>& cand,int required){
    vector<vector<int>> groups;
    for(int a:cand){
        bool put=false;
        for(auto& group:groups){
            bool fits=true;
            for(int b:group){
                bool forbidden=false;for(int r:f)if(sf(a,b,r)){forbidden=true;break;}
                if(!forbidden){fits=false;break;}
            }
            if(fits){group.push_back(a);put=true;break;}
        }
        if(!put){groups.push_back({a});if(int(groups.size())>=required)return required;}
    }
    return groups.size();
}
int main(int argc,char**argv){
    if(argc!=4)return 2;int target=stoi(argv[1]),d=stoi(argv[2]),idx=stoi(argv[3]);
    if(target<55||target>56||d<17||d>20)return 2;
    ifstream src("nine/eligible_"+to_string(d)+".txt");string line;
    for(int i=0;i<=idx;i++)if(!getline(src,line))return 3;
    vector<int> L;int val=0;for(char c:line){if(c>='0'&&c<='9')val=val*10+c-'0';else if(val){L.push_back(val);val=0;}}if(val)L.push_back(val);
    if(int(L.size())!=d)return 4;int un=0;for(int r:L)un|=r;
    if(un>=4096){cout<<"outside board\n";return 0;}
    constexpr int p=1<<12,full=(1<<13)-1;vector<int> P;for(int r:L)P.push_back(r|p);
    auto small=six();int otherCap=d>=19?17:d,threshold=0;
    for(int k=1;k<=6;k++){
        int budget=d;for(int a=0;a<12;a++){
            int c=0;for(int r:L)c+=(r>>a)&1;
            budget+=c>=k?16:otherCap;
        }
        if(budget<4*target)threshold=k;
    }
    if(!threshold)return 5;
    long long total=0,priced=0,open=0;int largest=0;
    for(int q=1;q<p;q<<=1){
        int co=0,requiredSites=p;vector<int> shared;
        for(int r:L)if(r&q){co++;requiredSites|=r^q;shared.push_back((r^q)|p);}
        if(co<threshold)continue;
        sort(shared.begin(),shared.end());vector<int> outside;
        for(int r=0;r<=full;r++)if(!(r&(p|q))&&pc(r)==4)outside.push_back(r);
        if(outside.size()!=330)return 7;
        vector<Mask> keep(8192);
        for(int r=0;r<=full;r++)if((r&q)&&pc(r)==4){
            Mask ok;ok.set();
            for(int a:P)if(a!=r)for(int j=0;j<330;j++)if(sf(a,r,outside[j]))ok.reset(j);
            keep[r]=ok;
        }
        for(int X=0;X<=full;X++)if(!(X&q)&&pc(X)==6&&(X&requiredSites)==requiredSites){
            int Y=full^X^q;
            auto arms=[&](int sites,bool near){
                array<vector<Arm>,11> ans;auto labels=positions(sites);int names[64]{};
                for(int x=1;x<64;x++)names[x]=names[x&(x-1)]|(1<<labels[countr_zero(unsigned(x))]);
                for(int k=7;k<=10;k++)for(const auto& type:small[k]){
                    if(near){
                        vector<int> sh;for(int t:type)if(names[t]&p)sh.push_back(names[t]);
                        if(sh.size()!=shared.size())continue;
                        sort(sh.begin(),sh.end());if(sh!=shared)continue;
                    }
                    Arm a;a.ok.set();
                    for(int t:type){int r=names[t]|q;a.rows.push_back(r);a.ok&=keep[r];}
                    ans[k].push_back(move(a));
                }
                return ans;
            };
            auto left=arms(X,true),right=arms(Y,false);
            for(int a=7;a<=10;a++)for(int b=7;b<=10;b++){
                if(a+b<17||a+b>otherCap)continue;
                int need=target-d-a-b+co;
                for(auto& u:left[a])for(auto& v:right[b]){
                    total++;Mask avail=u.ok&v.ok;int n=avail.count();
                    if(n<need)continue;
                    vector<int> fixed=P,ext;
                    for(int r:u.rows)if(!(r&p))fixed.push_back(r);
                    fixed.insert(fixed.end(),v.rows.begin(),v.rows.end());
                    for(int j=0;j<330;j++)if(avail[j])ext.push_back(outside[j]);
                    int e=classes(fixed,ext,need);largest=max(largest,int(fixed.size())+e);priced++;
                    if(e>=need){
                        open++;
                        cout<<"O "<<q<<' '<<X<<' '<<a<<' '<<b<<' '<<need;
                        for(int r:fixed)cout<<' '<<r;cout<<" |";for(int r:ext)cout<<' '<<r;cout<<'\n';
                    }
                }
            }
        }
    }
    cout<<"result "<<target<<' '<<d<<' '<<idx<<" threshold "<<threshold<<" total "<<total<<" color "<<priced<<" open "<<open<<" largest colored "<<largest<<endl;
}
