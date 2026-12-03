// Additional necessary conditions on a bijection between the remaining labels of two complete stars.
using PairGrade = array<array<GradeRows,V>,V>;
using PairMask = array<array<int,V>,V>;
static constexpr int nPrices=8;
using Charges = array<int,nPrices>;
array<array<Relation,512>,6> donorTrip;
map<const Template*,vector<Face>> cachedDonorFaces;
PairGrade pairWeight{};
PairMask pairGrade{};
array<array<Charges,V>,V> loss{};
Charges slack{};
array<int,V> donorGrade{},leafGrade{};
const vector<Face>& donorFaces(const Template& H){
    auto [it,fresh]=cachedDonorFaces.try_emplace(&H);
    if(!fresh)return it->second;
    for(int row:H.f){
        Face face;Triple tags;auto labels=verts(row);
        for(int i=0;i<3;i++){int bit=1<<labels[i],t=0;for(int r:H.f)if(r!=row)t+=int((r&row)==bit)+4*int((r&row)==(row^bit));
            tags[i]=t;face.labels[i]=labels[i];}
        for(int i=0;i<3;i++)face.ids[i]=word({tags[(i+1)%3],tags[(i+2)%3],tags[i]});
        it->second.push_back(face);
    }
    return it->second;
}
bool symmetricDegrees(const Template& H,int u,int atQ,bool& changed){
    for(auto f:donorFaces(H))for(int i=0;i<3;i++){
        int y=f.labels[i];auto& t=donorTrip[H.d-9][f.ids[i]];
        int mask=donorGrade[y]&t.outcomes(donorGrade[f.labels[(i+1)%3]],donorGrade[f.labels[(i+2)%3]]);
        if(!mask)return false;if(mask!=donorGrade[y]){donorGrade[y]=mask;changed=true;}
    }
    for(int x=0;x<V-1;x++)if(x!=u){
        int total=0;for(int y=0;y<V-1;y++)if(y!=atQ){pairGrade[x][y]&=donorGrade[x]&allowed[y];total|=pairGrade[x][y];}
        if(!total)return false;if(total!=donorGrade[x]){donorGrade[x]=total;changed=true;}
    }
    for(int y=0;y<V-1;y++)if(y!=atQ){
        int total=0;for(int x=0;x<V-1;x++)if(x!=u)total|=pairGrade[x][y];
        if(!total)return false;if(total!=allowed[y]){allowed[y]=total;changed=true;}
    }
    return true;
}
bool priceBijection(const Template& H,int u,int atQ,int rootWeight,int otherWeight){
    constexpr int n=V-2;
    constexpr array<int,nPrices> slope{48,56,64,72,80,88,64,76};
    constexpr array<int,nPrices> peakPrice{0,0,0,0,0,0,30,55};
    int xs[n+1]{},ys[n+1]{};for(int x=0,i=1;x<V-1;x++)if(x!=u)xs[i++]=x;for(int y=0,i=1;y<V-1;y++)if(y!=atQ)ys[i++]=y;
    for(int mode=0;mode<nPrices;mode++){
        constexpr int big=1000000;int C[n+1][n+1]{},U[n+1]{},W[n+1]{},mate[n+1]{},via[n+1]{};
        for(int i=1;i<=n;i++)for(int j=1;j<=n;j++){
            int x=xs[i],y=ys[j],opt=-big;
            for(int m=pairGrade[x][y];m;m&=m-1){int d=countr_zero(unsigned(m));opt=max(opt,pairWeight[x][y][d]-slope[mode]*d-peakPrice[mode]*int(d==15));}
            C[i][j]=-opt;
        }
        // Minimum costs, signed integer primal and dual optimal values.
        for(int i=1;i<=n;i++){mate[0]=i;int j0=0;array<int,n+1> best;best.fill(big*100);bool used[n+1]{};
            do{used[j0]=true;int i0=mate[j0],delta=big*100,next=0;
                for(int j=1;j<=n;j++)if(!used[j]){int val=C[i0][j]-U[i0]-W[j];if(val<best[j]){best[j]=val;via[j]=j0;}
                    if(best[j]<delta){delta=best[j];next=j;}}
                for(int j=0;j<=n;j++)if(used[j]){U[mate[j]]+=delta;W[j]-=delta;}else best[j]-=delta;
                j0=next;
            }while(mate[j0]);
            do{int j1=via[j0];mate[j0]=mate[j1];j0=j1;}while(j0);
        }
        int cost=0;for(int j=1;j<=n;j++){if(C[mate[j]][j]==big)return false;cost+=C[mate[j]][j];}assert(cost==-W[0]);
        int b=rootWeight+otherWeight+slope[mode]*(220-15-H.d)+2*peakPrice[mode]-cost-12228;if(b<0)return false;slack[mode]=b;
        for(int i=1;i<=n;i++)for(int j=1;j<=n;j++){int x=xs[i],y=ys[j];int extra=C[i][j]-U[i]-W[j];assert(extra>=0);
            loss[x][y][mode]=extra;if(extra>b)pairGrade[x][y]=0;}
    }
    return true;
}
bool bindPrice(int x,int y,int sign){
    bool ok=true;for(int m=0;m<nPrices;m++){slack[m]-=sign*loss[x][y][m];if(slack[m]<0)ok=false;}return ok;
}
bool finishGrade(const Template& H,int u,int q,const array<int,V>& mapping){
    leafGrade=allowed;int remain=((1<<(V-1))-1)^q;
    for(int x=0;x<H.span;x++)if(x!=u){int y=countr_zero(unsigned(mapping[x]));leafGrade[y]&=pairGrade[x][y];if(!leafGrade[y])return false;remain&=~(1<<y);}
    for(int y:verts(remain)){int mask=0;for(int x=H.span;x<V-1;x++)mask|=pairGrade[x][y];leafGrade[y]&=mask;if(!leafGrade[y])return false;}
    int lo=0,hi=0;for(int a:leafGrade){lo+=countr_zero(unsigned(a));hi+=bit_width(unsigned(a))-1;}return lo<=220&&220<=hi;
}
