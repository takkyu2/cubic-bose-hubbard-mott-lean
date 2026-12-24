constexpr int H=13;
constexpr bool marked=true;
#include "weight.hpp"
using std::string;
int cut;
vector<array<std::uint32_t,6>> last;
FILE *offers;
string lead;

// For each word use all block lengths. The unused suffix is the prefix of
// the next word. val[depth] sums the remaining unobserved directions.
std::map<I,I> count[15]; bool stats=false;
std::set<int> usedPatterns[16],local[16];
I localTotal[16];
void step_tree(int l,int s,Word& prefix,vector<I>& out,I extra){
    prefix[l]=s;
    if(l+1==len){
        W sum=0;
        for(int a=0;a<2*dim;a++){
            I best=terminal[s][a]*extra;
            int pick=len+1; I cost=terminal[s][a];
            int tail=level[l][s].child[a];
            for(int k=1;k<=len;k++){
                int j=len-k;
                I q=level[k-1][prefix[k-1]].weight;
                I y=q*val[j][tail];
                if(y<best){best=y;pick=k;cost=q;}
                if(j)tail=level[j][tail].tail;
            }
            if(stats){
                int id=pick>len?termid[s][a]:level[pick-1][prefix[pick-1]].id;
                assert(id>=0 && cost<INF);
                assert(up(best,Q) < (I(1)<<31));
                last[s][a]=up(best,Q);
                count[pick][cost]++;
                usedPatterns[pick].insert(id);
                local[pick].insert(id);
            }
            sum+=up(best,Q);
        }
        out[s]=up(sum,6);
        return;
    }
    int prev=-1;
    for(int a=0;a<2*dim;a++){
        int j=level[l][s].child[a];
        if(j<=prev)continue;
        if(stats)lead+=char(48+a);
        step_tree(l+1,j,prefix,out,extra);
        if(stats)lead.pop_back();
        prev=j;
    }
    if(l==cut && stats){
        for(int k=1;k<=len+1;k++){
            localTotal[k]+=local[k].size();
            for(int id:local[k]){
                auto t=entries[k][id];
                fprintf(offers,"%s %d %lu %lu\n",lead.c_str(),k,t.b,t.q);
            }
            local[k].clear();
        }
    }
}
void apply(vector<I>& out){
    for(int l=len-2;l>=0;l--){
        for(int i=0;i<int(level[l].size());i++){
            W a=0;
            for(int j=0;j<2*dim;j++)a+=val[l+1][level[l][i].child[j]];
            val[l][i]=up(a,6);
        }
    }
    I extra=val[0][0];
    Word prefix{};
    step_tree(0,0,prefix,out,extra);
}

// Write lexicographic blocks of upper bounds. Only the fixed prefix
// is canonical. The unobserved digits include every labeled direction.
using Labels=std::array<int,3>;
void block(vector<std::uint32_t>& buf,int depth,int m,int s,Labels lab,int used){
    if(!m){
        assert(depth<len && val[depth][s]<(I(1)<<31));
        buf.push_back(val[depth][s]); return;
    }
    for(int a=0;a<6;a++){
        int r=used; auto next=lab;
        int b=code(a,next.data(),r);
        if(depth==len-1){
            assert(m==1); buf.push_back(last[s][b]);
        } else {
            block(buf,depth+1,m-1,level[depth][s].child[b],next,r);
        }
    }
}
void output(string prefix,int s,Labels lab,int used){
    int l=prefix.size();
    int m=len-cut;
    for(int j=l?m:0;j<=m;j++){
        string name="v"+prefix+"_"+std::to_string(j)+".bin";
        FILE* file=fopen(name.c_str(),"wbx");assert(file);
        vector<std::uint32_t> buf;
        block(buf,l,j,s,lab,used);
        assert(fwrite(buf.data(),sizeof(std::uint32_t),buf.size(),file)==buf.size());
        assert(!fclose(file));
    }
    if(l==cut)return;
    for(int a=0;a<6;a++){
        auto next=lab;int r=used;
        if(code(a,next.data(),r)==a){
            output(prefix+char(48+a),level[l][s].child[a],next,r);
        }
    }
}

int main(int argc,char**argv){
    assert(argc==9);cut=atoi(argv[8]);
    dim=std::atoi(argv[1]); len=std::atoi(argv[2])-1;
    p=std::atoi(argv[3]); h=unit-p; G=std::atoi(argv[4]);
    int loops=std::atoi(argv[5]);
    onset=std::atoi(argv[7]); assert(onset>0&&onset<=unit);
    gamma_rate=std::atoi(argv[6]); assert(gamma_rate>0&&gamma_rate<=2*unit);
    assert(dim>=1&&dim<=3&&len>=2&&len<H&&p>=2000&&p<=8000&&G>=400000&&G<=5000000&&loops>=1);
    assert(dim==3 && 1<=cut && cut<len-1);
    power[0]=S;
    for(int i=1;i<=len+1;i++)power[i]=up(W(power[i-1])*3600000,G);
    Word steps{},sites{}; array<Point,H> path{};
    build(steps,sites,path,0,0); tails(); limitTable();
    for(int l=0;l<len;l++)val[l].assign(level[l].size(),B);
    auto &f=val[len-1]; vector<I> out(f.size());
    std::printf("d=%d width=%d p=%lu/10000 G=%lu/100000 overlap=%lu/10000 onset=%lu/10000 states=%zu integrals=%zu\n",
                dim,len+1,p,G,gamma_rate,onset,f.size(),integral.cache.size());
    std::fflush(stdout);
    for(int i=1;i<=loops;i++){
        apply(out);
        I ratio=0,maxi=0,mini=S;
        for(size_t j=0;j<f.size();j++){
            assert(f[j]>0&&out[j]>0);
            ratio=std::max(ratio,up(W(out[j])*1000000000000ULL,f[j]));
            maxi=std::max(maxi,out[j]);
            mini=std::min(mini,f[j]);
        }
        if(i%5==0){printf("i=%d ratio=%lu\n",i,ratio);fflush(stdout);}
        if(i==loops||ratio<=999990000000ULL){
            if(ratio<=1000000000000ULL){
                last.resize(f.size());
                offers=fopen("offers.txt","wx");
                assert(offers);
                stats=true;apply(out);
                assert(!fclose(offers));
                std::array<int,3> labels{-1,-1,-1};
                output("",0,labels,0);
            }
            for(int k=1;k<=len+1;k++){
                I t=0;for(auto x:count[k])t+=x.second;
                printf("k=%d rows=%lu costs=%zu patterns=%d local=%lu\n",k,t,count[k].size(),int(usedPatterns[k].size()),localTotal[k]);}
            std::printf("iteration=%d fmin=%lu scaled_max_ratio=%lu/1000000000000 %s\n",
                    i,mini,ratio,ratio<=1000000000000ULL?"PASS":"FAIL");
            return ratio<=1000000000000ULL?0:1;
        }
        for(size_t j=0;j<f.size();j++)f[j]=up(W(out[j])*B,maxi);
    }
    return 1;
}
