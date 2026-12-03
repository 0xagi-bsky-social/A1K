from pathlib import Path
from search import here,raw,change
s=(here/'cover.cpp').read_text()
s=s.replace('#include <map>','#include <map>\n#include <cstdlib>')
mark=(here/'role_weights.cpp').read_text().split('int graph(')[1].split('int main(')[0];s=s.replace('int main(', 'int graph('+mark+'int main(')
s=change(s,'assert(argc==5)','assert(argc==6)')
s=change(s,'const int maxW[6]',"""map<int,vector<array<int,3>>> roles;ifstream scores(argv[5]);assert(scores);int shape,grade,ww,bb;
    while(scores>>shape>>grade>>ww>>bb)roles[shape].push_back({grade,ww,bb});
    using Reward=array<int,8>;constexpr int ra[]={1,0,1,2,4,1,1,1},rb[]={0,1,1,1,1,2,4,8};
    const int maxW[6]""")
s=change(s,'auto impossible=[&](int high,int mask){',"""array<array<Reward,6>,17> local;for(auto& item:local)for(auto& slot:item)slot.fill(-100000);
        for(int j=0;j<v-1;j++){int g=graph(K,j);for(auto [d,w,b]:roles[g]){
            if(d==14&&w>weight)continue;auto &r=local[j][d-9];for(int t=0;t<8;t++)r[t]=max(r[t],ra[t]*w+rb[t]*b);}}
        auto impossible=[&](int high,int mask){""")
s=change(s,'if(mask>>i&1)a[i]=(1<<(high-9))-1;','''{if(mask>>i&1)a[i]=(1<<(high-9))-1;
                for(int g=0;g<6;g++)if(local[i][g][0]<0)a[i]&=~(1<<g);if(!a[i])return true;}''')
s=change(s,'            return false;','''            int lowHigh=(v==18?4:2)-1,maxHigh=(v==18?9:15)-1,loss=14*v-220;
            for(int t=0;t<8;t++){
                array<array<int,16>,34> old,next;for(auto& row:old)row.fill(-1000000);old[0][0]=0;
                for(int i=0;i<v-1;i++){
                    for(auto& row:next)row.fill(-1000000);
                    for(int l=0;l<=loss;l++)for(int h=0;h<=min(i,maxHigh);h++)if(old[l][h]>=0)
                       for(int m=a[i];m;m&=m-1){int g=countr_zero(unsigned(m)),j=5-g;
                           int H=h+(j==0);if(l+j<=loss&&H<=maxHigh)next[l+j][H]=max(next[l+j][H],old[l][h]+local[i][g][t]);}
                    old=next;}
                if(*max_element(old[loss].begin()+lowHigh,old[loss].begin()+maxHigh+1)<ra[t]*(11952-weight)+rb[t]*(216*14-weight))return true;
            }return false;''')
a=s.index('        set<int> candidates(');b=s.index('        assert(best>=12);',a)
s=s[:a]+'''        int best=0,count=0;
        for(int high=12;high<=14;high++){
            for(int co=1;co<=6;co++){int mask=0;for(int j=0;j<v-1;j++)if(multiplicity[j]>=co)mask|=1<<j;
                if(!mask||!impossible(high,mask))break;out<<root<<' '<<high<<' '<<mask<<'\\n';best=max(best,high);++count;}
        }
'''+s[b:]
(here/'role_cover.cpp').write_text(s)
