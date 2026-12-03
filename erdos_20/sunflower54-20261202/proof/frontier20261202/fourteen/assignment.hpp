// Duals for assigning every donor coordinate, including absent ones, to a distinct target.
template<class Matrix,class Range>
void supportAssignment(const Matrix& score,const Range& source,const Range& target,int j,
                       std::array<int,V>& left,std::array<int,V>& right){
    const int n=int(source.size());assert(n==int(target.size())&&n<V);
    std::array<int,V> u{},v{},owner{},way{};
    for(int i=1;i<=n;i++){
        owner[0]=i;int cur=0;
        std::array<int,V> minimum{};minimum.fill(100000000);
        std::array<bool,V> visited{};
        do{
            visited[cur]=true;int root=owner[cur],next=0,step=100000000;
            for(int col=1;col<=n;col++)if(!visited[col]){
                int reduced=-score[source[root-1]][target[col-1]][j]-u[root]-v[col];
                if(reduced<minimum[col]){minimum[col]=reduced;way[col]=cur;}
                if(minimum[col]<step){step=minimum[col];next=col;}
            }
            assert(next);
            for(int col=0;col<=n;col++){
                if(visited[col]){u[owner[col]]+=step;v[col]-=step;}else minimum[col]-=step;
            }
            cur=next;
        }while(owner[cur]);
        do{int prev=way[cur];owner[cur]=owner[prev];cur=prev;}while(cur);
    }
    for(int i=1;i<=n;i++){left[source[i-1]]=-u[i];right[target[i-1]]=-v[i];}
    // These integer inequalities suffice for the pruning rule, regardless of optimality.
    for(int x:source)for(int y:target)assert(score[x][y][j]<=left[x]+right[y]);
}
