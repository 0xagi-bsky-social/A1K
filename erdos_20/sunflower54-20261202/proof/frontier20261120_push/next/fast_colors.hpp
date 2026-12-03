// Project a single triple star onto a pair of candidate outside rows. A witness
// contains their intersection and misses their symmetric difference.
struct StarWitness {
    struct Half { unsigned contains[256]{}, avoids[256]{}; } part[2];
    void build(const std::vector<int>& rows){
        for(int side=0;side<2;side++){
            auto& h=part[side];
            unsigned incident[8]{};
            for(int i=0;i<int(rows.size());i++)for(int j=0;j<8;j++)
                if(rows[i]&(1<<(j+8*side)))incident[j]|=1u<<i;
            h.contains[0]=h.avoids[0]=(1u<<rows.size())-1;
            for(int m=1;m<256;m++){
                int prev=m&(m-1),pos=std::countr_zero(unsigned(m));
                h.contains[m]=h.contains[prev]&incident[pos];
                h.avoids[m]=h.avoids[prev]&~incident[pos];
            }
        }
    }
    bool forbids(int x,int y) const {
        int shared=x&y,apart=x^y;
        return part[0].contains[shared&255]&part[1].contains[shared>>8]
               &part[0].avoids[apart&255]&part[1].avoids[apart>>8];
    }
};
