"""Generate point-degree supports at both marked ends of the largest high-pair codegree."""
from search import here,change
s=(here/'cover.cpp').read_text()
graph=(here/'role_weights.cpp').read_text().split('int graph(')[1].split('int main(')[0]
s=s.replace('int main(', 'int graph('+graph+'int main(')
s=change(s,'assert(argc==5)','assert(argc==6)')
s=change(s,'const int maxW[6]',"""map<int,vector<array<int,3>>> pay;int gi,di,wi,bi;ifstream wf(argv[5]);assert(wf);
    while(wf>>gi>>di>>wi>>bi)pay[gi].push_back({di,wi,bi});
    const int maxW[6]""")
a=s.index('        auto impossible=');s=s[:a]+r'''
        constexpr int rates=5;
        constexpr int ra[rates]={1,0,1,1,4},rb[rates]={0,1,1,4,1};
        bool okAny=false;int shares[17];
        for(int i=0;i<v-1;i++)shares[i]=graph(K,i);
        for(int q=0;q<int(bit_width(unsigned(support)));q++){
          int co=multiplicity[q];
          for(int mode=0;mode<=1;mode++){
            // At the first endpoint, any other peak at the maximal codegree
            // has no larger link weight. At the second use the universal ceiling.
            using Pay=array<int,rates>;array<array<Pay,6>,17> value;
            for(auto& flags:value)for(auto& k:flags)k.fill(-100000);
            for(int j=0;j<v-1;j++)for(auto [d,w,b]:pay[shares[j]]){
              if(d==14&&(multiplicity[j]>co||(mode==1&&multiplicity[j]==co&&w>weight)))continue;
              for(int t=0;t<rates;t++)value[j][d-9][t]=max(value[j][d-9][t],ra[t]*w+rb[t]*b);}
            for(int h=v==17?2:4;h<=(v==17?15:9);h++){
              int z=14*h/55,r=14*h%55;
              if(55*z*(z-1)/2+r*z>co*h*(h-1)/2)continue;
              array<int,17> flags;flags.fill(0);bool invalid=false;
              for(int j=0;j<v-1;j++){for(int g=0;g<6;g++)if(value[j][g][0]>=0&&(j!=q||g==5))flags[j]|=1<<g;if(!flags[j])invalid=true;}
              int deficit=14*v-220,nh=h-1;
              bool changed=true;while(changed&&!invalid){
                changed=false;
                for(auto f:faces)for(int j=0;j<3;j++){
                  int i=f.site[j],m=flags[i]&bank[f.table[j]].possible[flags[f.site[(j+1)%3]]][flags[f.site[(j+2)%3]]];
                  if(m!=flags[i]){flags[i]=m;changed=true;if(!m)invalid=true;}}
                if(invalid)break;
                int los=0,his=0,lowh=0,highh=0;
                for(int i=0;i<v-1;i++){los+=6-bit_width(unsigned(flags[i]));his+=5-countr_zero(unsigned(flags[i]));lowh+=flags[i]==32;highh+=bool(flags[i]&32);}
                if(los>deficit||his<deficit||lowh>nh||highh<nh){invalid=true;break;}
                for(int i=0;i<v-1;i++)for(int m=flags[i],local=flags[i];m;m&=m-1){
                  int g=countr_zero(unsigned(m));
                  if(los-(6-int(bit_width(unsigned(local))))+5-g>deficit||his-(5-countr_zero(unsigned(local)))+5-g<deficit||
                     lowh-int(local==32)+int(g==5)>nh||highh-int(bool(local&32))+int(g==5)<nh){
                    flags[i]&=~(1<<g);changed=true;if(!flags[i])invalid=true;}}
                if(invalid||changed)continue;
                // Conditional per-site maximum via two integer knapsacks.
                constexpr int bad=-1000000;using Layer=array<array<int,16>,34>;
                array<Layer,18> left,right;
                for(int t=0;t<rates&&!invalid;t++){
                  for(int j=0;j<v;j++)for(int a=0;a<=deficit;a++){left[j][a].fill(bad);right[j][a].fill(bad);}
                  left[0][0][0]=right[v-1][0][0]=0;
                  auto step=[&](Layer& to,const Layer& from,int j){
                    for(int m=flags[j];m;m&=m-1){int g=countr_zero(unsigned(m)),l=5-g,x=(g==5),w=value[j][g][t];
                      for(int a=l;a<=deficit;a++)for(int b=x;b<=nh;b++)if(from[a-l][b-x]>=0)
                        to[a][b]=max(to[a][b],from[a-l][b-x]+w);}};
                  for(int j=0;j<v-1;j++){step(left[j+1],left[j],j);step(right[v-2-j],right[v-1-j],v-2-j);}
                  int cost=ra[t]*(11952-weight)+rb[t]*(216*14-weight);
                  if(left[v-1][deficit][nh]<cost){invalid=true;break;}
                  for(int j=0;j<v-1;j++)for(int m=flags[j];m;m&=m-1){int g=countr_zero(unsigned(m)),l=5-g,x=g==5;
                    int top=bad;for(int a=0;a+l<=deficit;a++)for(int b=0;b+x<=nh;b++)
                      top=max(top,left[j][a][b]+right[j+1][deficit-a-l][nh-b-x]+value[j][g][t]);
                    if(top<cost){flags[j]&=~(1<<g);changed=true;if(!flags[j])invalid=true;}}
                }
              }
              if(!invalid){out<<root<<' '<<q<<' '<<mode<<' '<<h;for(int i=0;i<v-1;i++)out<<' '<<flags[i];out<<'\n';okAny=true;}
            }
          }
        }
        cout<<root<<" admissible "<<okAny<<endl;
    }
    assert(index==200);
}
'''
(here/'polar_domains.cpp').write_text(s)
