// Shared traversal of a relative board for the different degree-17 target types.
#define main nonadjacent_single_main
#include "../nonadj.cpp"
#undef main
#include <memory>
struct Target{
    int a,b,limit;OrientedSide &left;OrientedSide right;vector<int>sum,active;ofstream log;
    long long retained=0,empty=0,open=0;int peak=0;
    Target(int a,int b,OrientedSide &left,string far,int n,int threshold)
      :a(a),b(b),limit(threshold),left(left),right("orient_"+far+".txt",n),sum(left.faces.size()*right.faces.size()),log("batch_"+to_string(a)+"_"+to_string(b)+".log"){}
    void add(const Pattern &l,Word bad,Word hLeft,Mask lb,bool bFull,int cap,int k){
        if(l.empty())return;
        const Pattern&r=right.permitted(bad);if(r.empty())return;
        if(k)retained++;else empty++;
        if(cap<=0)return;Word hr=bFull?right.bySubset[lb]:0;
        int width=right.faces.size();
        for(int i:l){int top=cap-popcount(left.faces[i]&hLeft);if(top<=0)continue;
            for(int j:r){int add=top-popcount(right.faces[j]&hr);if(add<=0)continue;
                int cell=i*width+j;if(!sum[cell])active.push_back(cell);sum[cell]+=add;
            }
        }
    }
    void finish(int board){
        int w=right.faces.size();
        for(int c:active){
            if(sum[c]>=limit){log<<"open "<<board<<' '<<c/w<<' '<<c%w<<' '<<sum[c]<<'\n';open++;}
            peak=max(peak,sum[c]);sum[c]=0;
        }
        active.clear();
    }
    void summary(int boards,long long traces){
        log<<"summary types "<<a<<' '<<b<<" boards "<<boards<<" layouts "<<(long long)boards*sum.size()<<" traces "<<traces
          <<" retained_board_traces "<<retained<<" feasible_empty "<<empty<<" upper_outside "<<peak<<" open"<<limit<<" "<<open<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==3||argc==4);int a=stoi(argv[1]),n2=stoi(argv[2]),sourceDegree=argc==4?stoi(argv[3]):17;ifstream manifest;int mobile=17;ifstream mobileConfig("target_degree.txt");if(mobileConfig)mobileConfig>>mobile;manifest.open(mobile==17?"../shapes17.txt":"target_shapes.txt");ifstream fs("first_"+to_string(a)+".txt");assert(fs&&manifest);
    vector<Mask> first;Mask m;while(fs>>m)first.push_back(m);assert(int(first.size())==sourceDegree);
    OrientedSide nine("9"),ten("10");vector<unique_ptr<Target>> tags;int idx=0;
    string l,r;while(manifest>>l>>r){
        int count=(r=="q"||r.starts_with("seven_"))?7:6;
        if((sourceDegree!=17||idx>=a)&&count==n2)tags.emplace_back(new Target(a,idx,l=="9"?nine:ten,r,count,55-sourceDegree-mobile));
        idx++;
    }
    if(tags.empty())return 0;
    ifstream br("boards_"+to_string(a)+"_"+to_string(n2)+".txt");assert(br);
    int n,board=0;long long traces=0;
    while(br>>n){
        vector<int> lab1(6),lab2(n2);for(auto&i:lab1)br>>i;for(auto&i:lab2)br>>i;
        Relative u,v;u.set(lab1,first);v.set(lab2,first);
        auto visit=[&](Mask t,Mask la,Mask lb,int k){
            traces++;
            auto ba=u.invalid(t,la,nine);const auto& L9=nine.permitted(ba);
            if(L9.empty())return;const auto& L10=ten.permitted(ba);
            auto bb=v.invalid(t,lb,tags[0]->right);
            int cap=k==0?1000:k==1?20:k==2?6:k==3?2:1;
            if(k&&k<4)for(Mask s:first)cap-=((s&t)==t);
            Word hL=(k&&k<4&&!(t&~u.support))?nine.bySubset[la]:0;
            bool bfull=(k&&k<4&&!(t&~v.support));
            for(auto& w:tags)w->add(&w->left==&nine?L9:L10,bb,hL,lb,bfull,cap,k);
        };
        auto walk=[&](auto&& self,Mask t,Mask la,Mask lb,int k,int end)->void{
            visit(t,la,lb,k);if(k==4)return;
            for(int i=0;i<end;i++)self(self,t|(1u<<i),la|u.named[i],lb|v.named[i],k+1,i);
        };
        walk(walk,0,0,0,0,n);
        for(auto&w:tags)w->finish(board);
        board++;
    }
    for(auto&w:tags)w->summary(board,traces);
}
