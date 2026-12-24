// Space words and exact-time integrals for one marked open excitation line.
// H is the maximum number of vertical segments; marked = true includes open-line switches.
// C++17. All upper bounds are integers in units of 1 / S, rounded upward.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <set>
#include <string>
#include <vector>
using I = std::uint64_t;
using W = __uint128_t;
using std::array;
using std::vector;

constexpr I S=I(1)<<46, unit=10000;
static int len, dim;
static I p,h, gamma_rate, G, onset;  // p,h are rates in units 10^-4. G in 10^-5.
I up(W a, W b){
    W z=(a+b-1)/b;
    assert(z<=UINT64_MAX && b>0);
    return I(z);
}
using Word=array<int,H>;
using Point=array<int,3>;

const I factors[]={10000,10000,8799,9332,9607,9760,9898};
I mark(I k){return k<=6?factors[k]:unit;}
constexpr I Q=I(1)<<29, B=I(1)<<30;
I power[20];
struct Integrator{
    std::map<I,I> cache;
    array<I,1<<(H+1)> f{};
    // Word x lists site names for successive vertical segments, starting at 0.
    I operator()(const Word &x,int n){
        I key=1;
        for(int j=0;j<n;j++)key=key*16+x[j];
        auto it=cache.find(key);
        if(it!=cache.end())return it->second;
        // Factor at a cut separating disjoint sites.
        for(int j=1;j<n;j++){
            bool disjoint=true;
            for(int k=j;k<n;k++)if(x[k]<j)disjoint=false; // name is first position
            if(disjoint){
                Word y{};
                for(int k=j;k<n;k++)y[k-j]=x[k]-j;
                I a=(*this)(x,j),b=(*this)(y,n-j);
                return cache[key]=up(W(a)*b,S);
            }
        }
        const int full=(1<<(n+1))-1;
        f[0]=S;
        for(int m=1;m<full;m++){
            // The processed times precede the others. Count active lines.
            int cnt[H]={}, active[H]={}; bool bad=false; I rate=0;
            for(int j=0;j<n;j++){
                int bits=(m>>j)&3;
                int &c=cnt[x[j]];
                if(bits==1){ // upward
                    if(c<0){bad=true;break;}
                    rate+=p+gamma_rate*c;
                    ++c;
                    if constexpr(marked) active[x[j]]|=1<<j;
                }else if(bits==2){ // downward
                    if(c!=0){bad=true;break;}
                    c=-1;
                    rate+=h;
                }
            }
            if(bad){f[m]=0;continue;}
            assert(rate>0);
            W sum=0;
            for(int rest=m;rest;rest&=rest-1){
                int j=__builtin_ctz(unsigned(rest));
                I prev=f[m^(1<<j)];
                if(!prev)continue;
                if(marked && j>0 && (m&(1<<(j-1))) && (active[x[j-1]]&((1<<(j-1))-1))){
                    int k=cnt[x[j-1]]+1;
                    assert(k>=2 && k<=n);
                    if(k<=6)prev=up(W(prev)*mark(k),unit);
                }
                if(j<n && !(m&(1<<(j+1)))){
                    I k=cnt[x[j]]; assert(k>=1 && k<=I(n));
                    if(marked && k<=6 && (active[x[j]]>>(j+1)))
                        prev=up(W(prev)*mark(k),unit);
                    sum+=k==1?W(2)*prev:up(W(prev)*onset*(k+1),unit*k);
                }else sum+=prev;
            }
            f[m]=up(sum*unit,6*rate);
        }
        W final=0;
        for(int j=0;j<=n;j++)final+=f[full^(1<<j)];
        return cache[key]=up(final,1);
    }
} integral;

// A vertex at depth m stands for a spatial word of m directed steps,
// modulo signed axis permutations. child[a] counts the actual labeled edges.
I keymask(const Word &x, int n){
    I z=0;
    for(int j=1;j<n;j++)
        for(int i=0;i<j;i++)if(x[i]==x[j]){
            assert((i-j)%2==0);
            z|=I(1)<<((j-1)*(j-1)/4+i/2);
        }
    return z;
}
bool linked(const Word &x, int n){
    int j0=n-1;
    for(int j=n-1;j>0;j--){
        j0=std::min(j0,x[j]);
        if(j0==j) return false;
    }
    return true;
}
constexpr I INF=I(1)<<32;
struct Quote{I q,b;};
struct Node{
    int child[6]{},tail=0;
    I weight=0; int id=-1;
};
vector<Node> level[H];
vector<array<std::uint32_t,6>> terminal;

int code(int a,int* labels,int& nused){
    int j=a/2;
    if(labels[j]<0){labels[j]=2*nused+(a&1); ++nused;}
    return labels[j]^(a&1);
}
vector<Quote> entries[H+1];
std::map<I,int> ids[H+1];
vector<array<int,6>> termid;
int identify(const Word&x,int n,I q){
    if(!linked(x,n)) return -1;
    auto &t=entries[n];
    auto b=keymask(x,n);
    auto a=ids[n].emplace(b,int(t.size()));
    if(a.second)t.push_back({q,b});
    assert(t[a.first->second].q==q);
    return a.first->second;
}
void limitTable(){
    for(int l=0;l<len;l++)for(auto &t:level[l]){
        t.weight=(t.id<0?INF:entries[l+1][t.id].q);
    }
    for(size_t i=0;i<termid.size();i++)for(int j=0;j<6;j++){
        int t=termid[i][j]; terminal[i][j]=(t<0?INF-1:std::min(INF-1,entries[len+1][t].q));
    }
}
void build(Word& steps,Word& sites,array<Point,H>& path,int l,int used){
    int me=int(level[l].size());
    level[l].emplace_back();
    Node& w=level[l].back();
    w.weight=up(W(integral(sites,l+1))*power[l+1],W(S)*(S/Q));
    w.id=identify(sites,l+1,w.weight);
    if(l+1==len){
        std::array<int,6> ix;
        // Read one more direction before choosing the length of the prefix.
        // Store the last integral with 29 fractional bits, rounded upward.
        array<std::uint32_t,6> hword{};
        for(int a=0;a<2*dim;a++){
            Point q=path[l];
            q[a/2]+=1-2*(a&1);
            sites[l+1]=l+1;
            for(int i=0;i<=l;i++)if(path[i]==q){sites[l+1]=i;break;}
            I wt=up(W(integral(sites,l+2))*power[l+2],W(S)*(S/Q));
            assert(wt<=UINT32_MAX);
            hword[a]=std::uint32_t(wt); ix[a]=identify(sites,l+2,wt);
        }
        assert(me==int(terminal.size()));
        terminal.push_back(hword);termid.push_back(ix);
        return;
    }
    int lab[3]={0,2,4};
    for(int j=used;j<3;j++)lab[j]=-1;
    for(int a=0;a<2*dim;a++){
        int tmp[3]={lab[0],lab[1],lab[2]}, u=used;
        int m=code(a,tmp,u);
        if(a!=m){assert(m<a);w.child[a]=w.child[m];continue;}
        w.child[a]=int(level[l+1].size());
        steps[l]=a;
        path[l+1]=path[l];
        path[l+1][a/2]+=1-2*(a&1);
        sites[l+1]=l+1;
        for(int i=0;i<=l;i++)if(path[i]==path[l+1]){sites[l+1]=i;break;}
        build(steps,sites,path,l+1,u);
    }
    assert(int(level[l].size())==me+1);
}
void tails(){
    // Canonicalize each word with its first direction removed.
    for(int l=1;l<len;l++)for(Node &w: level[l]){
        // Filled below via the parent of w.
        w.tail=-1;
    }
    assert(len>=2);
    level[1][0].tail=0;
    // Record the canonical relabeling of axes for each suffix.
    struct Info{int lab[3];int used;};
    vector<Info> info(1,Info{{-1,-1,-1},0});
    for(int l=1;l+1<len;l++){
        vector<Info> next(level[l+1].size());
        for(int s=0;s<int(level[l].size());s++){
            auto &w=level[l][s];
            for(int a=0;a<2*dim;a++){
                int j=w.child[a];
                Info r=info[s];
                int b=code(a,r.lab,r.used);
                int dest=level[l-1][w.tail].child[b];
                int &t=level[l+1][j].tail;
                if(t<0){t=dest;next[j]=r;}
                else assert(t==dest);
            }
        }
        info.swap(next);
    }
    int l=len-1;
    for(int s=0;s<int(level[l].size());s++){
        Node &w=level[l][s];
        for(int a=0;a<2*dim;a++){
            Info r=info[s];
            int b=code(a,r.lab,r.used);
            w.child[a]=level[l-1][w.tail].child[b];
        }
    }
}
vector<I> val[H];
