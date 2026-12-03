// Exterior trace cells after deleting a row through, or away from, the unique sixteen-point.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Cells=array<unsigned char,16>;using Row=array<uint16_t,4>;using Word=array<int,4>;
int main(int argc,char**argv){
    assert(argc==8);ifstream token(argv[1]),cells(argv[2],ios::binary),a15(argv[3],ios::binary),a16(argv[4],ios::binary);
    ofstream root(argv[5]),outrows(argv[6],ios::binary),patterns(argv[7]);assert(token&&cells&&a15&&a16&&root&&outrows&&patterns);
    vector<Word> all;map<Word,int> pos;Word w;while(token>>w[0]>>w[1]>>w[2]>>w[3]){pos[w]=all.size();all.push_back(w);}
    set<Row> alph[2],ret;Row row;for(int j=0;j<2;++j){auto& f=j?a16:a15;while(f.read(reinterpret_cast<char*>(row.data()),8)){sort(row.begin(),row.end());alph[j].insert(row);}}
    auto names=[&](Cells const& c,Row& row){
        for(int i=0;i<4;++i){
            Word word{};for(int m=0;m<16;++m)if(m>>i&1)word[0]+=c[m];
            int k=1;for(int j=0;j<4;++j)if(j!=i)word[k++]=c[(1<<i)|(1<<j)]+4*c[15^(1<<j)];
            sort(word.begin()+1,word.end());auto it=pos.find(word);if(it==pos.end())return false;row[i]=it->second;
        }return true;
    };
    Cells c;int total=0,rooted=0,ordinary=0;set<vector<int>> anch,neigh;
    while(cells.read(reinterpret_cast<char*>(c.data()),16)){
        ++total;assert(names(c,row));int high=-1;
        for(int i=0;i<4;++i)if(all[row[i]][0]==16){assert(high==-1);high=i;}
        int minCount=0,maxCount=0;bool good=true;
        for(int mask=0;mask<15;++mask)if(c[mask]){
            Cells after=c;--after[mask];Row d;
            if(!names(after,d)){good=false;break;}
            sort(d.begin(),d.end());bool can15=alph[0].count(d),can16=alph[1].count(d);
            if(high>=0){if(!(mask>>high&1?can15:can16)){good=false;break;}}
            else{
                int k=popcount(unsigned(mask)),cap=(k==3?1:k==2?2:k==1?6:c[0]>=19?11:16);
                int lo=can16?0:c[mask],hi=can15?min<int>(cap,c[mask]):0;
                if(lo>hi){good=false;break;}minCount+=lo;maxCount+=hi;
            }
        }
        if(!good||(high<0&&(minCount>16||maxCount<16)))continue;
        Row sorted=row;sort(sorted.begin(),sorted.end());ret.insert(sorted);
        if(high<0)++ordinary;else ++rooted;
        for(int x=0;x<4;++x){
            if(high==x){
                // Three ordered ordinary sites identify an actual root triple.
                vector<int> z;for(int y=0;y<4;++y)if(y!=x)z.push_back(y);
                do{
                    vector<int> item;for(int y:z)item.push_back(c[(1<<x)|(1<<y)]+4*c[15^(1<<y)]);
                    for(int m=0;m<8;++m){int src=0;for(int j=0;j<3;++j)if(m>>j&1)src|=1<<z[j];item.push_back(c[src]);}
                    anch.insert(item);
                }while(next_permutation(z.begin(),z.end()));
            }
            vector<int> others;for(int y=0;y<4;++y)if(x!=y)others.push_back(y);
            do{
                vector<int> key{all[row[x]][0]};for(int y:others)key.push_back(c[(1<<x)|(1<<y)]+4*c[15^(1<<y)]);
                for(int y:others)key.push_back(all[row[y]][0]);neigh.insert(key);
            }while(next_permutation(others.begin(),others.end()));
        }
    }
    for(auto r:ret)outrows.write(reinterpret_cast<char*>(r.data()),8);
    for(auto const& q:anch){for(int x:q)root<<x<<' ';root<<'\n';}
    for(auto const& q:neigh){for(int x:q)patterns<<x<<' ';patterns<<'\n';}
    cout<<"actual cells "<<total<<" possible rooted "<<rooted<<" exterior "<<ordinary<<" row types "<<ret.size()
        <<" literal rooted patterns "<<anch.size()<<" partner degree templates "<<neigh.size()<<endl;
}
