// High center p with P10/P9 on 12 labels; second nine avoids p in its component.
#define main archived_second_p9_main
#include "../../frontier20261107/research/target56/p9_double/second_p9/probe.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=4)return 2;const int N=atoi(argv[3]);Rows P;for(int base:{0,6}){if(base==0)P.push_back(7);for(auto f:faces)P.push_back((1u<<(base+f[0]))|(1u<<(base+f[1]))|(1u<<(base+f[2])));}
    ifstream a(argv[1]),b(argv[2]);Mask z;Rows shapes;while(b>>z)shapes.push_back(z);int site,n,id=0;array<int,6> w;long long done=0,survive=0;
    while(a>>site>>n){for(int &k:w)a>>k;Rows A,common;for(auto r:P){if(site>=0 && (r>>site&1))common.push_back(r^(1u<<site));else A.push_back(r);}threshold=N-20-17+common.size();
        Rows tr;Mask S=0;for(int i=0;i<6;++i){S|=1u<<w[i];for(int j=i+1;j<6;++j)for(int k=j+1;k<6;++k)tr.push_back((1u<<w[i])|(1u<<w[j])|(1u<<w[k]));}
        Rows ts{0};for(int i=0;i<n;++i)if(i!=site){int m=ts.size();for(int j=0;j<m;++j)if(cardinal(ts[j])<4)ts.push_back(ts[j]|(1u<<i));}
        for(int o=0;o<12;++o){Rows B;for(Mask s=shapes[o];s;s&=s-1)B.push_back(tr[__builtin_ctz(s)]);array<Rows,10> lists;
            for(auto t:ts){Mask bad=0;for(int j=0;j<10;++j){Mask r=B[j],i=r&t;for(auto h:A)if((h&r)==i && (h&t)==i){bad|=1u<<j;break;}if(cardinal(bad)>1)break;}
                if(not bad){for(auto& dst:lists)dst.push_back(t);}else if(cardinal(bad)==1)lists[__builtin_ctz(bad)].push_back(t);
            }
            for(int del=0;del<10;++del){Rows Q=B;Q.erase(Q.begin()+del);Rows roots[2]={A,Q};const Rows& allowed=lists[del];int sum=0,tran=0;
                for(Mask t:allowed){int k=cardinal(t);auto cap=k==0?100000:k==1?17:k==2?6:k==3?2:1;if(k&&k<4){for(auto h:A)cap-=(h&t)==t;for(auto h:Q)cap-=(h&t)==t;for(auto h:common)cap-=(h&t)==t;}cap=max(0,cap);sum+=cap;if(all_of(Q.begin(),Q.end(),[&](Mask h){return h&t;}))tran+=cap;}
                sum=min(sum,sum-tran+13);if(sum>=threshold)sum=packing(allowed,roots,common,sum);
                if(sum>=threshold){++survive;cout<<"open "<<id<<' '<<site<<' '<<o<<' '<<del<<' '<<sum<<' '<<threshold<<'\n';}++done;
            }
        }++id;
    }cout<<"summary domains "<<id<<" cases "<<done<<" open "<<survive<<'\n';
}
