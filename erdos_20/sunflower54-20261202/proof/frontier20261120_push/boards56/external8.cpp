// A noncooccurring site has a marked intersecting 8 of one of the three types.
#define main archive_second
#include "../../frontier20261107/research/target56/p9_double/second_p9/probe.cpp"
#undef main
using W=unsigned long long;
int main(int argc,char**argv){
 if(argc!=6)return 2;int k=atoi(argv[3]),N=atoi(argv[4]),capq=atoi(argv[5]);threshold=N-20-capq;Rows P;for(int base:{0,6}){if(!base)P.push_back(7);for(auto f:faces)P.push_back((1u<<(base+f[0]))|(1u<<(base+f[1]))|(1u<<(base+f[2])));}
 vector<W> shapes;W v;ifstream si(argv[2]);while(si>>v)shapes.push_back(v);ifstream in(argv[1]);int n,index=0,hi=0;long long total=0,keep=0;
 while(in>>n){vector<int> a(k);for(auto&i:a)in>>i;Rows tr;for(int i=0;i<k;++i)for(int j=i+1;j<k;++j)for(int h=j+1;h<k;++h)tr.push_back(1u<<a[i]|1u<<a[j]|1u<<a[h]);Rows ys{0};for(int i=0;i<n;++i){int n0=ys.size();for(int j=0;j<n0;++j)if(cardinal(ys[j])<4)ys.push_back(ys[j]|1u<<i);}
 struct row{Mask t;W bad,contains;int cap;};vector<row> options;
 for(auto t:ys){W b=0,h=0;for(int i=0;i<(int)tr.size();++i){auto r=tr[i],s=r&t;if(s==t)h|=1ull<<i;for(auto x:P)if((x&r)==s&&(x&t)==s){b|=1ull<<i;break;}}
   int c=cardinal(t);int g=c==0?10000:c==1?16:c==2?6:c==3?2:1;if(c&&c<4)for(auto r:P)g-=(r&t)==t;if(g>0)options.push_back({t,b,h,g});
 }
 for(int d=0;d<(int)shapes.size();++d){auto s=shapes[d];Rows Q;for(int j=0;j<(int)tr.size();++j)if(s>>j&1)Q.push_back(tr[j]);Rows allowed;int cap=0;for(auto [t,b,h,g]:options)if(!(b&s)){int a=g;if(t&&cardinal(t)<4)a-=__builtin_popcountll(h&s);if(a>0){allowed.push_back(t);cap+=a;}}Rows roots[2]={P,Q};if(cap>=threshold)cap=packing(allowed,roots,{},cap);hi=max(hi,cap);if(cap>=threshold){cout<<"open "<<index<<' '<<d<<' '<<cap<<'\n';++keep;}++total;}++index;
 }cout<<"summary "<<k<<" domains "<<index<<" placements "<<total<<" open "<<keep<<" max-upper "<<hi<<'\n';
}
