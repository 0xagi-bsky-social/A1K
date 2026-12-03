// Direct labeled choices of the missing rows at corner zero on the 17-site board.
#include <algorithm>
#include <bit>
#include <iostream>
#include <vector>
using namespace std;
int bits(int m){return popcount(unsigned(m));}
bool sunflower(int a,int b,int c){return (a&b)==(a&c)&&(a&b)==(b&c);}
bool contains_nine(const vector<int>& rows,int bit){
    int n=rows.size();vector<int> links(n);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if((rows[i]&rows[j])!=bit)links[i]|=1<<j;
    auto search=[&](auto&& self,int mask,int need)->bool{
        if(!need)return true;
        while(bits(mask)>=need){
            int i=countr_zero(unsigned(mask));mask&=mask-1;
            if(self(self,mask&links[i],need-1))return true;
        }
        return false;
    };
    return search(search,(1<<n)-1,9);
}
int main(){
    int k,degree,n,pt;
    while(cin>>k>>degree>>n>>pt){
        int bit=1<<pt;
        vector<int> fixed(n),at,extras,available;
        for(auto& r:fixed){cin>>r;if(r&bit)at.push_back(r);}
        for(int a=4;a<17;a++)for(int b=a+1;b<17;b++)for(int c=b+1;c<17;c++){
            int row=bit|(1<<a)|(1<<b)|(1<<c);bool ok=true;
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(sunflower(fixed[i],fixed[j],row))ok=false;
            if(ok)available.push_back(row);
        }
        auto visit=[&](auto&& self,int start)->void{
            if(int(at.size())==degree){
                if(contains_nine(at,bit))return;
                cout<<k;for(int row:extras)cout<<' '<<row;cout<<'\n';return;
            }
            for(int j=start;j<int(available.size());j++){
                int row=available[j];bool ok=true;
                for(int a:extras)for(int b:fixed)if(sunflower(a,b,row))ok=false;
                for(int i=0;i<int(extras.size());i++)for(int h=0;h<i;h++)if(sunflower(extras[i],extras[h],row))ok=false;
                if(ok){
                    extras.push_back(row);at.push_back(row);self(self,j+1);at.pop_back();extras.pop_back();
                }
            }
        };
        visit(visit,0);
    }
}
