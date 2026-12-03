struct LocalMateBounds{
    std::array<unsigned char,(1<<17)> cap{},miss{};
    void load(){
        const char* name=getenv("SUNFLOWER_MATE_BOUNDS");assert(name);std::ifstream in(name);assert(in);
        int s,k,g,num=0;while(in>>s>>k>>g){
            assert(s>0&&s<(1<<17)&&std::popcount(unsigned(s))==4&&g>=k&&g<=20&&!cap[s]);
            cap[s]=g;miss[s]=k;++num;
        }
        assert(in.eof()&&num==2380);
    }
    bool possible(const Bits& live,const std::vector<int>& fixed,const std::vector<int>& outside,
                  int D,int need,int rawGlobal)const{
        int score=0;for(int j=D;j<int(fixed.size());j++)score+=cap[fixed[j]]+miss[fixed[j]];
        std::array<int,37> hist{};for(auto i=live._Find_first();i<columns;i=live._Find_next(i))++hist[cap[outside[i]]+miss[outside[i]]];
        for(int z=36;z>=0&&need;z--){int take=std::min(need,hist[z]);score+=z*take;need-=take;}
        return !need&&rawGlobal+6*score>=18480;
    }
};
