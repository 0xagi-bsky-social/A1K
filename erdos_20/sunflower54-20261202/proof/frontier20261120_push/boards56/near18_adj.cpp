// Enumerate all 18-root completions on two six-sites beside a cooccurring 19/20 root.
#define main archived_adjacent_main
#include "../../frontier20261107/research/target56/two_large_roots/adjacent_fast.cpp"
#undef main
long long boards18=0,layouts[2]{},unclosed[2]{};int maxBound[2]{};
void run18(int id,int ori,int count,const Rows& secondFar,int total){
    ++boards18;Rows pure[2]={nearPure,nearPure};pure[0].insert(pure[0].end(),firstFar.begin(),firstFar.end());pure[1].insert(pure[1].end(),secondFar.begin(),secondFar.end());
    struct T{Mask trace,banned;};array<vector<T>,16> traces;
    auto visit=[&](Mask t){
        Mask mask=0,duplicate=0;array<Mask,15>bads{};
        for(int i=0;i<15;++i){Mask r=pure[0][i],v=r&t;for(int j=0;j<15;++j){Mask s=pure[1][j];if((s&r)==v&&(s&t)==v)bads[i]|=1u<<j;}duplicate|=mask&bads[i];mask|=bads[i];}
        for(int i=0;i<=15;++i){Mask left=i?mask&(duplicate|~bads[i-1]):mask;if(cardinal(left)<=2)traces[i].push_back({t,left});}
    };
    visit(0);for(int i=0;i<count;++i){Mask a=1u<<i;visit(a);for(int j=0;j<i;++j){Mask b=a|(1u<<j);visit(b);for(int k=0;k<j;++k){Mask c=b|(1u<<k);visit(c);for(int h=0;h<k;++h)visit(c|(1u<<h));}}}
    auto judge=[&](int ip,Mask iq,int missing){
        int damage=bool(ip)||missing>=0;Rows keep[2],both=shared;
        for(int i=0;i<15;++i){if(i+1!=ip)keep[0].push_back(pure[0][i]);if(!(iq>>i&1))keep[1].push_back(pure[1][i]);}
        if(missing>=0)both.erase(both.begin()+missing);
        int rooted=keep[0].size()+keep[1].size()+both.size();threshold=total-rooted;Rows allowed;int u=0;
        for(auto v:traces[ip])if(!(v.banned&~iq)){allowed.push_back(v.trace);u+=fiber(v.trace,keep,both);}
        if(u>=threshold)u=packing(allowed,keep,both,u);
        ++layouts[damage];maxBound[damage]=max(maxBound[damage],rooted+u);
        if(u>=threshold){++unclosed[damage];cout<<"open "<<id<<' '<<ori<<' '<<ip<<' '<<iq<<' '<<missing<<' '<<rooted<<' '<<u<<'\n';}
    };
    for(int ip=0;ip<=15;++ip)for(int j=0;j<15;++j)for(int k=0;k<j;++k)judge(ip,(1u<<j)|(1u<<k),-1);
    for(int s=0;s<5;++s)for(int j=0;j<15;++j)judge(0,1u<<j,s);
}
int main(int argc,char**argv){
    if(argc!=4)return 2;int N=atoi(argv[3]);Rows f=apply(Block{20,0,1,2,3,4});for(auto r:f)if(r&(1u<<20))shared.push_back(r^(1u<<20));else nearPure.push_back(r);
    firstFar=apply(Block{5,6,7,8,9,10});ifstream si(argv[2]);Rows orient;Mask v;while(si>>v)orient.push_back(v);
    ifstream in(argv[1]);int n,id=0;Block b;
    while(in>>n){for(int& x:b)in>>x;Rows allRows=all(b);for(int j=0;j<(int)orient.size();++j){Rows selected;for(Mask s=orient[j];s;s&=s-1)selected.push_back(allRows[__builtin_ctz(s)]);run18(id,j,n,selected,N);}++id;}
    cout<<"summary boards "<<boards18<<" layouts "<<layouts[0]<<' '<<layouts[1]<<" max_upper "<<maxBound[0]<<' '<<maxBound[1]<<" open_at_"<<N<<' '<<unclosed[0]<<' '<<unclosed[1]<<'\n';
}
