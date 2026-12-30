// Standalone exhaustive check of P3 and P5 on eleven binary rows.
// A column is an 11-bit integer. Vertices and projected targets have
// separate bit sets. No precomputed data or representative lists are used.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <memory>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <string>
#include <vector>
using namespace std;
using I = uint64_t;
void require(bool ok,const char* why){if(!ok)throw runtime_error(why);}
int size_of(unsigned x){return popcount(x);}

static_assert(sizeof(unsigned) >= 4, "32-bit target masks required");
constexpr int M=2047;
using Cols=array<int,13>;
// A column with fewer 1s comes first. At equal weights, the LARGER
// eleven-bit integer comes first. Equal rows put their ones at high bits.
int key(int x){return size_of(x)*2048-x;}
int top(int x,int n){return ((1<<n)-1)<<(x-n);}
int compact(int x,const vector<int>& cells){
    int y=0,end=11;
    for(int c:cells){y|=top(end,size_of(x&c));end-=size_of(c);}
    return y;
}
// Enumerate all tied-weight column orders. For a fixed column order,
// sorting complete row strings maximizes the column integers in succession.
bool least(const Cols& a,int k){
    int order[5];iota(order,order+k,0);
    while(next_permutation(order,order+k)){
        bool tied=true;
        for(int j=0;j<k;j++)if(size_of(a[order[j]])!=size_of(a[j]))tied=false;
        if(!tied)continue;
        int r[11]{};
        for(int j=0;j<k;j++)for(int i=0;i<11;i++)
            r[i]=2*r[i]+((a[order[j]]>>i)&1);
        sort(r,r+11);
        for(int j=0;j<k;j++){
            int x=0;
            for(int i=0;i<11;i++)x|=((r[i]>>(k-1-j))&1)<<i;
            if(x>a[j])return false;
            if(x<a[j])break;
        }
    }
    return true;
}
// Truth tables for explicit sphere unions used on the first five columns.
unsigned ball[6][32],side[6][2];
void setup(){
    for(int k:{3,5})for(int i=0;i<(1<<k);i++){
        side[k][size_of(i)&1]|=1u<<i;
        for(int j=0;j<(1<<k);j++)if(size_of(i^j)<=(k-3)/2)ball[k][i]|=1u<<j;
    }
}
int classes(initializer_list<int> cols){
    int k=cols.size();
    unsigned covered=0;
    for(int i=0;i<11;i++){
        int r=0;for(int x:cols)r=r*2+((x>>i)&1);
        covered|=ball[k][r];
    }
    return int((~covered&side[k][0])==0)+int((~covered&side[k][1])==0);
}
bool direct(initializer_list<int> cols){return classes(cols)>0;}


// For widths 9 and 11 a parity extension is mandatory. Complementing
// a column toggles the common row parity and the target parity together.
// Puncturing the last bit leaves an unconstrained target of length k-1.
// The deleted bit can be restored uniquely and the distance has parity R.
bool punctured_cover(const Cols& a,int k,int radius){
    int row[11]{};
    for(int j=0;j<k-1;j++)for(int i=0;i<11;i++)
        row[i]=2*row[i]+((a[j]>>i)&1);
    for(int x=0;x<(1<<(k-1));x++){
        int i=0;
        while(i<11&&size_of(row[i]^x)>radius)++i;
        if(i==11)return false;
    }
    return true;
}

// Direct set-cover search on Q_6. Translation puts one center at 0.
// At each node branch on the first available center covering a chosen
// uncovered target. Earlier branches may be excluded in the later ones.
struct Six {
    I ball6[64]{};
    I visited=0;
    Six(){
        for(int x=0;x<64;x++)for(int y=0;y<64;y++)
            if(size_of(x^y)<=1)ball6[x]|=I(1)<<y;
    }
    bool cover(I todo,I free_centers,int budget){
        ++visited;
        if(todo==0)return true;
        if(popcount(todo)>7*budget)return false;
        int fewest=8; I choices=0;
        for(I unseen=todo;unseen;unseen&=unseen-1){
            I b=ball6[countr_zero(unseen)]&free_centers;
            int n=popcount(b);
            if(n<fewest){fewest=n;choices=b;if(n<=1)break;}
        }
        for(;choices;choices&=choices-1){
            int center=countr_zero(choices);
            free_centers &= ~(I(1)<<center);
            if(cover(todo&~ball6[center],free_centers,budget-1))return true;
        }
        return false;
    }
    bool possible(int k){return cover(~ball6[0],~I(1),k-1);}
};

struct Job{Cols a;vector<int> tail;};
// Keep the least sequence under the column key and row permutations
// through depth five. The available masks stay in numeric ascending order.
// A smaller packed key for a later column would improve the current prefix.
// Retain actual masks, including all ties in packed key.
void first(Cols a,int k,const vector<int>& cells,const vector<int>& available,
           int target_cols,vector<Job>& out){
    if(k==5){out.push_back({a,available});return;}
    vector<int> keys;
    for(int y:available)keys.push_back(key(compact(y,cells)));
    for(size_t i=0;i<available.size();i++){
        int x=available[i];
        if(key(x)!=keys[i])continue;
        a[k]=x;
        if(!least(a,k+1))continue;
        vector<int> next;
        for(size_t j=0;j<available.size();j++){
            int y=available[j];
            // Test patterns 11, 10 and 01. A 00 is automatic as weights are <= 5.
            if(keys[j]<keys[i]||!(x&y)||!(x&~y)||!(y&~x))continue;
            bool ok=true;
            for(int p=0;p<k&&ok;p++)ok=direct({a[p],x,y});
            for(int p=0;p<k&&ok;p++)for(int q=0;q<p&&ok;q++)for(int s=0;s<q&&ok;s++)
                ok=direct({a[p],a[q],a[s],x,y});
            if(ok)next.push_back(y);
        }
        if(int(next.size())<target_cols-1-k)continue;
        vector<int> split;
        for(int c:cells)for(int d:{c&x,c&~x})if(d)split.push_back(d);
        first(a,k+1,split,next,target_cols,out);
    }
}
// Local indices in each individual graph, not global 11-bit column numbers.
template<int B> struct Set{
    I w[B];
    void add(int i){w[i/64]|=I(1)<<(i%64);}
    void remove(int i){w[i/64]&=~(I(1)<<(i%64));}
    int count()const{int s=0;for(I x:w)s+=popcount(x);return s;}
    Set operator&(const Set& b)const{
        Set out;for(int i=0;i<B;i++)out.w[i]=w[i]&b.w[i];return out;
    }
    Set operator|(const Set& b)const{
        Set out;for(int i=0;i<B;i++)out.w[i]=w[i]|b.w[i];return out;
    }
};
struct Count{
    I jobs=0,nodes[14]{},largest=0;
    void merge(const Count& s){
        jobs+=s.jobs;largest=max(largest,s.largest);
        for(int i=0;i<=13;i++)nodes[i]+=s.nodes[i];
    }
};
template<int B> struct Graph{
    using S=Set<B>;
    // yes[g] and no[g] index vertices with a 1 or 0 somewhere on row mask g.
    S yes[2048],no[2048],adj[64*B];
    Cols a;
    const vector<int>& t;
    Count& total;
    int target_cols;
    Cols* found;
    bool found_ok=false;
    int index_of[2048]{};
    // After fixing two or four columns, a target needs the next bit
    // precisely when its distance to the closest row is 0 or 1, respectively.
    bool triple(int x,int y,S& pool,int need){
        int p=x&y,q=M^(x|y),r=x&~y,s=y&~x;
        S equal1=yes[p]&yes[q],unequal1=yes[r]&yes[s];
        pool=pool&((equal1&no[r]&no[s])|(unequal1&no[p]&no[q]));
        return pool.count()>=need;
    }
    bool five(int w,int x,int y,int z,S& pool,int need){
        // For each triple of target bits, H is its exact cell, L its
        // distance-one shell. Add z's bit in both ways and test the two
        // possible parity promises in parallel.
        int h[8]={M&~w&~x&~y,M&w&~x&~y,M&~w&x&~y,M&w&x&~y,
                  M&~w&~x&y,M&w&~x&y,M&~w&x&y,M&w&x&y};
        S even=pool,odd=pool;
        for(int i=0;i<8;i++){
            int l=h[i^1]|h[i^2]|h[i^4];
            if(!(h[i]&z)){
                int g=h[i]|(l&z);
                if(size_of(i)&1){even=even&no[g];odd=odd&yes[g];}
                else            {even=even&yes[g];odd=odd&no[g];}
            }
            if(!(h[i]&~z)){
                int g=h[i]|(l&~z);
                if(size_of(i)&1){even=even&yes[g];odd=odd&no[g];}
                else            {even=even&no[g];odd=odd&yes[g];}
            }
        }
        pool=even|odd;
        return pool.count()>=need;
    }
    // The fixed graph handles subsets whose other columns are all among
    // the initial five. Later, begin=5 tests subsets using a newer column.
    bool compatible(int begin,int k,int x,S& pool,int need){
        for(int i=k-1;i>=begin;i--)if(!triple(a[i],x,pool,need))return false;
        for(int i=k-1;i>=begin;i--)for(int j=i-1;j>=1;j--)for(int l=j-1;l>=0;l--)
            if(!five(a[i],a[j],a[l],x,pool,need))return false;
        return true;
    }
    // Split into solutions containing a minimum-degree vertex and those
    // omitting it. No coloring, no subgraph isomorphism test.
    void branch(S pool,int k){
        total.nodes[k]++;
        // The XOR of all columns must be 0 or M. At a one-column
        // deficit only the unique light orientation can occur.
        // This shortcut deliberately permits extra arrays: no P3/P5
        // test involving this last mask is needed to reject the cover.
        if((target_cols==9||target_cols==11)&&k==target_cols-1){
            int z=0;
            for(int j=0;j<k;j++)z^=a[j];
            if(size_of(z)>5)z^=M;
            int v=index_of[z];
            if(v<0||!(pool.w[v/64]&(I(1)<<(v%64))))return;
            a[k]=z;
            total.nodes[k+1]++;
            if(punctured_cover(a,k+1,(target_cols-5)/2))
                throw logic_error("unexpected small-radius parity cover");
            return;
        }

        if(k==target_cols){
            if(found){*found=a;found_ok=true;return;}
            throw logic_error("13 columns found");
        }
        int n=pool.count(),d=target_cols-k;
        while(n>=d&&!found_ok){
            int best=n,v=-1;
            for(int j=0;j<B&&best>=d-1;j++)for(I b=pool.w[j];b;b&=b-1){
                int u=64*j+countr_zero(b);
                int deg=(pool&adj[u]).count();
                if(deg<best){best=deg;v=u;if(best<d-1)break;}
            }
            require(v>=0,"self edge");
            pool.remove(v);--n;
            if(best<d-1)continue;
            a[k]=t[v];
            if(d==1)branch(S{},k+1);
            else{
                S neighbors=pool&adj[v];
                if(compatible(5,k,a[k],neighbors,d-1))branch(neighbors,k+1);
            }
        }
    }
    Graph(const Job& job,Count& stats,int target=13,Cols* out=nullptr)
        :a(job.a),t(job.tail),total(stats),target_cols(target),found(out){
        require(target_cols>=6&&target_cols<=13,"invalid target width");
        int n=t.size();
        require(n<=B*64,"local graph overflow");
        if(target==9||target==11){
            fill(index_of,index_of+2048,-1);
            for(int j=0;j<n;j++)index_of[t[j]]=j;
        }
        yes[0]=no[0]=S{};
        for(int j=0;j<11;j++){
            S one{},zero{};
            for(int i=0;i<n;i++)((t[i]>>j)&1?one:zero).add(i);
            for(int q=0;q<(1<<j);q++){
                yes[q+(1<<j)]=yes[q]|one;
                no[q+(1<<j)]=no[q]|zero;
            }
        }
    }
    bool search(){
        int n=t.size();
        total.jobs++;total.largest=max(total.largest,I(n));
        S all{};
        for(int i=0;i<n;i++)all.add(i);
        // A forward pass deletes vertices unable to have target_cols-6 neighbors.
        // Edges to subsequently deleted vertices disappear on intersection.
        for(int i=0;i<n;i++){
            S row=all;row.remove(i);
            if(!compatible(0,5,t[i],row,target_cols-6))all.remove(i);
            else adj[i]=row;
        }
        if(all.count()>=target_cols-5)branch(all,5);
        return found_ok;
    }
};

bool run_job(const Job& job,Count& c,int target_cols,Cols* found=nullptr){
    int n=job.tail.size();
    if(n<=64)return make_unique<Graph<1>>(job,c,target_cols,found)->search();
    if(n<=128)return make_unique<Graph<2>>(job,c,target_cols,found)->search();
    if(n<=256)return make_unique<Graph<4>>(job,c,target_cols,found)->search();
    if(n<=512)return make_unique<Graph<8>>(job,c,target_cols,found)->search();
    return make_unique<Graph<16>>(job,c,target_cols,found)->search();
}

// Compare the prefix's literal ball unions with the actual graph filters.
// Repeat the masks across four words so every bit, including each side of
// every word boundary, is checked. No control job enters the search.
void control(const vector<int>& c,array<int,3> expected3,array<int,3> expected5){
    const int n=c.size();
    Job job{};
    for(int pos=0;pos<256;pos++)job.tail.push_back(c[pos%n]);
    Count unused{};
    auto graph=make_unique<Graph<4>>(job,unused);
    for(int k:{3,5}){
        array<int,3> sets{},checks{};
        // Each k-set occurs k times, once for each choice of last column.
        for(int fixed=0;fixed<(1<<n);fixed++)if(size_of(fixed)==k-1){
            int x[4]{},m=0;
            for(int i=0;i<n;i++)if(fixed&(1<<i))x[m++]=c[i];
            vector<bool> pass(n);
            Set<4> pool{};
            bool all=true;
            for(int i=0;i<n;i++)if(!(fixed&(1<<i))){
                int h=k==3 ? classes({x[0],x[1],c[i]})
                           : classes({x[0],x[1],x[2],x[3],c[i]});
                ++checks[h];
                if((1<<i)>fixed)++sets[h]; // Count only the largest index last.
                pass[i]=h>0;
                if(!h)all=false;
                for(int pos=i;pos<256;pos+=n)pool.add(pos);
            }
            int need=pool.count(); // A single rejection must fail this threshold.
            bool ok=k==3 ? graph->triple(x[0],x[1],pool,need)
                         : graph->five(x[0],x[1],x[2],x[3],pool,need);
            require(ok==all,"bit-set threshold disagrees with direct tests");
            for(int pos=0;pos<256;pos++){
                bool kept=(pool.w[pos/64]>>(pos%64))&1;
                require(kept==pass[pos%n],"bit-set membership disagrees with direct test");
            }
        }
        require(sets==(k==3?expected3:expected5),"projection counts disagree");
        for(int h=0;h<3;h++)require(checks[h]==k*sets[h],"last-column counts disagree");
        cout<<"11 x "<<n<<" P"<<k<<" (none, one, both) "<<sets[0]<<" "<<sets[1]<<" "<<sets[2]
            <<", last-column checks "<<accumulate(checks.begin(),checks.end(),0)
            <<", rejected "<<checks[0]<<endl;
    }
}

// All pairs are complete, but the missing 000 and 111 have opposite parity.
void negative_triple(){
    Job job{{},{1080,806,213}};
    Count unused{};
    auto graph=make_unique<Graph<4>>(job,unused);
    const auto& c=job.tail;
    for(int last=0;last<3;last++){
        int x=c[(last+1)%3],y=c[(last+2)%3],z=c[last];
        unsigned pairs=0,triples=0;
        for(int i=0;i<11;i++){
            int p=2*((x>>i)&1)+((y>>i)&1);
            pairs|=1u<<p;
            triples|=1u<<(2*p+((z>>i)&1));
        }
        require(pairs==0b1111,"incomplete pair in negative P3 control");
        require(triples==0b01111110,"unexpected rows in negative P3 control");
        require(!direct({x,y,z}),"direct test accepted negative P3 control");
        Set<4> pool{};
        pool.add(last);
        bool ok=graph->triple(x,y,pool,1);
        require(!ok&&pool.count()==0,"bit-set test accepted negative P3 control");
    }
    cout<<"11 x 3 P3 negative control, last-column checks 3, rejected 3"<<endl;
}

// End-to-end positive search control at target width 12 using the same
// prefix generator, graph builder, degree pruning, and branching routine.
void positive_search_control(const vector<int>& available){
    const array<int,12> published={7,11,51,92,403,707,849,866,1234,1249,1347,1555};
    const array<int,12> canon={1792,1664,1632,464,1612,1603,1562,1557,1113,1078,598,569};
    // Verify that canon is obtained from the published 11 x 12 example by
    // complementing heavy columns, permuting rows, and sorting by column key.
    const array<int,11> row_perm={9,10,7,8,6,5,4,3,2,1,0};
    array<int,12> mapped{};
    for(int j=0;j<12;j++){
        int c=published[j];
        if(size_of(c)>5)c^=M;
        int mc=0;
        for(int i=0;i<11;i++)if((c>>row_perm[i])&1)mc|=1<<i;
        mapped[j]=mc;
    }
    sort(mapped.begin(),mapped.end(),[](int x,int y){return key(x)<key(y);});
    require(mapped==canon,"canonical 11 x 12 witness mismatch");
    array<int,3> p3{},p5{};
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++)
        ++p3[classes({canon[a],canon[b],canon[c]})];
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++)
        for(int d=c+1;d<12;d++)for(int e=d+1;e<12;e++)
            ++p5[classes({canon[a],canon[b],canon[c],canon[d],canon[e]})];
    require((p3==array<int,3>{0,180,40}),"canonical 11 x 12 P3 counts disagree");
    require((p5==array<int,3>{0,666,126}),"canonical 11 x 12 P5 counts disagree");

    vector<Job> jobs12;
    first({},0,{M},available,12,jobs12);
    const Job* matched=nullptr;
    for(const auto& job:jobs12){
        bool eq=true;
        for(int j=0;j<5;j++)if(job.a[j]!=canon[j]){eq=false;break;}
        if(eq){
            require(!matched,"duplicate canonical 11 x 12 prefix");
            matched=&job;
        }
    }
    require(matched!=nullptr,"canonical 11 x 12 prefix missing from jobs12");
    for(int j=5;j<12;j++)
        require(binary_search(matched->tail.begin(),matched->tail.end(),canon[j]),
                "canonical 11 x 12 tail column missing from candidate pool");

    Count stats12{};
    Cols found{};
    bool ok=run_job(*matched,stats12,12,&found);
    require(ok,"11 x 12 search failed to recover a 12-column array");
    for(int i=0;i<12;i++){
        int c=found[i];
        require(c>=0&&c<=M&&size_of(c)>=2&&size_of(c)<=5,
                "recovered 12-column mask out of admissible range");
        for(int j=i+1;j<12;j++)
            require(c!=found[j],"duplicate column in recovered 12-column array");
    }
    int triples=0,fives=0;
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++){
        require(direct({found[a],found[b],found[c]}),
                "recovered 12-column array failed direct P3 check");
        ++triples;
    }
    for(int a=0;a<12;a++)for(int b=a+1;b<12;b++)for(int c=b+1;c<12;c++)
        for(int d=c+1;d<12;d++)for(int e=d+1;e<12;e++){
            require(direct({found[a],found[b],found[c],found[d],found[e]}),
                    "recovered 12-column array failed direct P5 check");
            ++fives;
        }
    require(triples==220&&fives==792,"unexpected projection check counts");
    cout<<"11 x 12 end-to-end search control: prefix found in "<<jobs12.size()
        <<" tasks, pool retained all 7 tail columns, valid 12-column array recovered "
          "(all "<<triples<<" triples and "<<fives<<" five-sets pass direct checks)"<<endl;
}


void check_bases(const vector<int>& available){
    // At radius zero a word covers only itself.
    require((1<<4)>11,"Q4 size");
    cout<<"R=0: 16 targets, at most 11 covered"<<endl;
    Six small;
    require(small.possible(12),"Q6 positive control failed");
    small.visited=0;
    require(!small.possible(11),"unexpected 11-center cover of Q6");
    cout<<"R=1: 12-center control accepted, 11 excluded, nodes "<<small.visited<<endl;
    for(int width:{9,11}){
        vector<Job> jobs;
        first({},0,{M},available,width,jobs);
        cout<<"width "<<width<<" prefixes "<<jobs.size()<<endl;
        vector<Count> counts(jobs.size());
        atomic<size_t> at{0};
        auto worker=[&]{
            for(size_t j=at++;j<jobs.size();j=at++)run_job(jobs[j],counts[j],width);
        };
        thread one(worker),two(worker),three(worker);
        worker();one.join();two.join();three.join();
        Count c{};
        for(const auto& part:counts)c.merge(part);
        require(c.jobs==jobs.size()&&c.jobs>0,"incomplete base run");
        cout<<"R="<<(width-5)/2<<": nodes[5.."<<width<<"]";
        for(int k=5;k<=width;k++)cout<<" "<<c.nodes[k];
        cout<<", no parity cover"<<endl;
    }
    cout<<"PASS: base cases 0 through 3."<<endl;
}

int main(int argc,char** argv){
    setup();
    control({7,11,51,92,403,707,849,866,1234,1249,1347,1555},
            {0,180,40},{0,666,126});
    control({237,599,696,820,842,930,1182,1574,1595,1728,1804,1912,1921},
            {0,189,97},{13,750,524});
    negative_triple();
    vector<int> available;
    for(int x=0;x<=M;x++)if(size_of(x)>=2&&size_of(x)<=5)available.push_back(x);
    if(argc==2 && string(argv[1])=="--bases"){
        check_bases(available);return 0;
    }
    require(argc==1,"usage: verify [--bases]");
    positive_search_control(available);
    vector<Job> jobs;
    first({},0,{M},available,13,jobs);
    cout<<"13-column array checks, initial tasks "<<jobs.size()<<endl;
    vector<Count> counts(jobs.size());
    atomic<size_t> at{0};
    auto worker=[&]{
    for(size_t j=at++;j<jobs.size();j=at++){
        run_job(jobs[j],counts[j],13);
    }};
    thread one(worker),two(worker),three(worker);
    worker();one.join();two.join();three.join();
    Count totals[6]{};
    for(size_t i=0;i<jobs.size();i++)totals[size_of(jobs[i].a[0])].merge(counts[i]);
    for(int w=2;w<=5;w++){
        const auto& c=totals[w];
        require(c.jobs&&c.nodes[5],"no tasks");
        cout<<"weight "<<w<<" tasks "<<c.jobs<<" max vertices "<<c.largest<<" nodes[5..13]";
        for(int j=5;j<=13;j++)cout<<" "<<c.nodes[j];
        cout<<endl;
    }
    cout<<"PASS: no 11 x 13 array satisfies P3 and P5."<<endl;
}
