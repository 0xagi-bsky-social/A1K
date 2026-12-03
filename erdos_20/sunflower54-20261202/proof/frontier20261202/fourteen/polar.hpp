// A family must use one common number of maximum-degree sites throughout a placement.
struct PeakDomains {
    using Entry=std::array<std::array<unsigned char,17>,16>;
    std::array<std::array<std::array<Entry,2>,17>,200> tables{};
    std::array<std::array<unsigned,17>,17> compatible{};
    const Entry* left=nullptr;const Entry* right=nullptr;
    int leftMark=0,rightMark=0;unsigned initial=0;
    void load(const std::string& path){
        std::ifstream f(path);if(!f)throw std::runtime_error("missing colored-grade domains");
        int i,q,m,h;while(f>>i>>q>>m>>h){
            auto& a=tables.at(i).at(q).at(m).at(h);
            for(int j=0;j<V-1;j++){int mask;f>>mask;assert(mask>0&&mask<=63);a[j]=mask;}
            assert(a[q]==32);
        }if(!f.eof())throw std::runtime_error("truncated colored-grade domain");
    }
    bool prepare(int a,int q,int b,int u){
        leftMark=q;rightMark=u;left=&tables.at(a).at(q)[1];right=&tables.at(b).at(u)[0];initial=0;
        for(int h=2;h<16;h++)if((*left)[h][q]&&(*right)[h][u])initial|=1u<<h;
        for(int x=0;x<V-1;x++)for(int y=0;y<V-1;y++){
            unsigned g=0;for(unsigned k=initial;k;k&=k-1){int h=std::countr_zero(k);
                if((*left)[h][y]&(*right)[h][x])g|=1u<<h;}compatible[x][y]=g;
        }
        return initial!=0;
    }
    bool complete(const std::array<int,V>& mapping,int span,int free,unsigned states)const{
        std::array<int,V> inv;inv.fill(-1);
        for(int x=0;x<span;x++)if(x!=rightMark){assert(mapping[x]);inv[std::countr_zero(unsigned(mapping[x]))]=x;}
        for(unsigned k=states;k;k&=k-1){int h=std::countr_zero(k),lo=0,hi=0,must=0,may=0;
            bool valid=true;
            for(int y=0;y<V-1;y++)if(y!=leftMark){
                int x=inv[y];if(x<0){assert(free&(1<<y));x=span;assert(x<V-1);}
                unsigned z=(*left)[h][y]&(*right)[h][x];if(!z){valid=false;break;}
                lo+=9+std::countr_zero(z);hi+=8+std::bit_width(z);must+=z==32;may+=bool(z&32);
            }
            if(valid&&lo<=192&&hi>=192&&must<=h-2&&may>=h-2)return true;
        }return false;
    }
};
