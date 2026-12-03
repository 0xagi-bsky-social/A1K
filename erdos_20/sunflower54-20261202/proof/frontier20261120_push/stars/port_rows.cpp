#include <algorithm>
#include <array>
#include <bit>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <cstdint>
using Signature=std::array<int,3>;
using Row=std::array<uint16_t,4>;
int main(int argc,char** argv){
    if(argc<3||argc>4)return 2;
    int gain=argc==4&&std::string(argv[3])=="--eighteen"?2:int(argc==4&&std::string(argv[3])=="--nineteen");
    bool tight=gain>0;
    std::ifstream in(argv[1]);std::ofstream out(argv[2],std::ios::binary);
    if(!in||!out)return 3;
    std::map<Signature,std::vector<std::pair<int,uint16_t>>> tokens;
    int d=0;Signature sig{};uint16_t total=0;
    while(in>>d>>sig[0]>>sig[1]>>sig[2])tokens[sig].push_back({d,total++});
    std::set<int> seen;
    std::set<Row> rows;
    std::set<std::array<int,7>> corners;
    for(int h=0;h<16;h++)for(int ew=0;ew<4096;ew++){
        std::array<int,4> mark{},base{},ds{},score{};
        int T=std::popcount((unsigned)h),e[4][4]={},pair[4][4]={};
        for(int i=0;i<4;i++)mark[i]=(h>>i)&1;
        int k=0,sum=0;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            int g=(ew>>(2*k++))&3;
            sum+=g;e[i][j]=e[j][i]=g;
            pair[i][j]=pair[j][i]=1+g+T-mark[i]-mark[j];
        }
        int code=h*4096+ew;
        if(seen.count(code))continue;
        std::array<int,4> perm{0,1,2,3};
        do{
            int z=0,b=0,pos=0;
            for(int i=0;i<4;i++){b|=mark[perm[i]]<<i;for(int j=i+1;j<4;j++)z|=e[perm[i]][perm[j]]<<(2*pos++);}
            seen.insert(b*4096+z);
        }while(std::next_permutation(perm.begin(),perm.end()));
        std::array<Signature,4>S{};bool valid=true;
        for(int i=0;i<4;i++){
            base[i]=1+T-mark[i];int jx=0;
            for(int j=0;j<4;j++)if(i!=j){base[i]+=e[i][j];S[i][jx++]=4*mark[j]+e[i][j];}
            std::sort(S[i].begin(),S[i].end());
            if(!tokens.count(S[i]))valid=false;
        }
        if(!valid)continue;
        Row port;
        auto fill=[&](auto&& self,int i,int ds_sum,int exceptional)->void{
            if(i==4){
                if(ds_sum<40+gain+2*T+sum||ds_sum>47+2*T+sum)return;
                if(tight && std::count(ds.begin(),ds.end(),16)>1)return;
                for(int omit=0;omit<4;omit++){
                    int uni=ds_sum-ds[omit]+1+mark[omit];
                    for(int x=0;x<4;x++)for(int y=x+1;y<4;y++)if(x!=omit&&y!=omit)uni-=pair[x][y];
                    if(uni<29+gain)return;
                }
                if(argc==4&&!tight){
                    for(int x=0;x<4;x++){
                        std::array<std::pair<int,int>,3> cols;int k=0;
                        for(int y=0;y<4;y++)if(x!=y)cols[k++]={4*mark[y]+e[x][y],ds[y]};
                        std::sort(cols.begin(),cols.end());
                        corners.insert({ds[x],cols[0].first,cols[1].first,cols[2].first,cols[0].second,cols[1].second,cols[2].second});
                    }
                }
                Row sorted=port;std::sort(sorted.begin(),sorted.end());rows.insert(sorted);return;
            }
            for(auto [dd,ix]:tokens[S[i]]){
                int sing=dd-base[i],cc=dd+sing;
                if(sing<0||sing>8||cc>24||cc<7||(exceptional&&cc==24)||dd<6+gain)continue;
                bool yes=true;
                for(int j=0;j<i;j++)if(dd+ds[j]-pair[i][j]<18+gain)yes=false;
                if(!yes)continue;
                ds[i]=dd;score[i]=cc;port[i]=ix;
                self(self,i+1,ds_sum+dd,exceptional+(cc==24));
            }
        };
        fill(fill,0,0,0);
    }
    if(argc==4&&!tight){std::ofstream cfile(argv[3]);for(const auto& a:corners){for(int z:a)cfile<<z<<' ';cfile<<'\n';}}
    for(const auto&r:rows)out.write(reinterpret_cast<const char*>(r.data()),sizeof(r));
    std::cout<<"tokens "<<total<<" row configurations "<<rows.size()<<" covered labeled fibre shapes "<<seen.size()<<std::endl;
    return seen.size()!=65536;
}
