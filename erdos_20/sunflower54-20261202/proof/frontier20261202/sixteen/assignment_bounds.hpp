// Maximum total of eighteen site scores for prescribed degree multiplicities.
// The deleted-row/deleted-column optima give exact ceilings for each forced star.
struct AssignmentBounds {
    static constexpr int N=18, inf=100000;
    int optimum, rest[19][10];
    AssignmentBounds(const std::vector<int>& counts,const Grade& hist,const int mx[19][10]) {
        int cls[N+1]{},grade[N+1]{},n=0;for(int c=0;c<int(counts.size());++c)for(int j=0;j<counts[c];++j)cls[++n]=c;assert(n==N);
        n=0;for(int d=0;d<10;++d)for(int j=0;j<hist[d];++j)grade[++n]=d;assert(n==N);
        int u[N+1]{},v[N+1]{},p[N+1]{},way[N+1]{};
        for(int i=1;i<=N;++i){
            int cur=0;p[0]=i;int mi[N+1];std::fill(mi,mi+N+1,inf*10);bool used[N+1]{};
            do {
                used[cur]=true;int r=p[cur],delta=inf*10,next=0;
                for(int j=1;j<=N;++j)if(!used[j]){
                    int z=-mx[cls[r]][grade[j]]-u[r]-v[j];if(z<mi[j]){mi[j]=z;way[j]=cur;}
                    if(mi[j]<delta){delta=mi[j];next=j;}
                }
                for(int j=0;j<=N;++j){if(used[j]){u[p[j]]+=delta;v[j]-=delta;}else mi[j]-=delta;}cur=next;
            }while(p[cur]);
            do {int j=way[cur];p[cur]=p[j];cur=j;}while(cur);
        }
        optimum=v[0];int dist[N+1][N+1]{},match[N+1]{};
        for(int j=1;j<=N;j++){int i=p[j];match[i]=j;for(int t=1;t<=N;t++){
            dist[j][t]=-mx[cls[i]][grade[t]]-u[i]-v[t];assert(dist[j][t]>=0);
        }}
        for(int k=1;k<=N;k++)for(int i=1;i<=N;i++)for(int j=1;j<=N;j++)dist[i][j]=std::min(dist[i][j],dist[i][k]+dist[k][j]);
        for(auto& row:rest)std::fill(row,row+10,-inf*10);
        for(int i=1;i<=N;i++)for(int j=1;j<=N;j++){
            int c=cls[i],d=grade[j];int w=optimum+u[i]+v[j]-dist[j][match[i]];
            assert(rest[c][d]==-inf*10||rest[c][d]==w);rest[c][d]=w;
        }
    }
};
