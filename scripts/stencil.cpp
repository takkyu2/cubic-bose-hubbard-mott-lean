// Generate integer witnesses for Lanes.check. The build does not link this
// program into Lean. The packed inequalities are checked by the kernel.
#include <cassert>
#include <cstdint>

namespace {
using I=std::uint64_t;
using W=__uint128_t;
constexpr I factors[]={10000,10000,8799,9332,9607,9760,9898};
constexpr I common=360360, unit=10000, den=common*unit*unit;
inline I mark(unsigned k){return k<=6?factors[k]:unit;}
}

extern "C" void stencil(I* values,int n,I key,I p){
    assert(n>=1 && n<=15 && 0<p && p<unit);
    unsigned x[15];
    for(int i=0;i<n;i++)x[i]=(key>>(4*i)) & 15;
    const unsigned full=(1u<<(n+1))-1;
    values[0]=I(1)<<46;
    values[full]=0;
    for(unsigned m=1;m<full;m++){
        unsigned active[16]={};
        unsigned below=0;
        I price=0;
        bool allowed=true;
        for(int i=0;i<n;i++){
            unsigned y=x[i], t=(m>>i)&3;
            if(t==1){
                if((below>>y)&1){allowed=false;break;}
                price+=p+9982*__builtin_popcount(active[y]);
                active[y]|=1u<<i;
            }else if(t==2){
                if(((below>>y)&1)||active[y]){allowed=false;break;}
                below|=1u<<y;
                price+=unit-p;
            }
        }
        if(!allowed){values[m]=0;continue;}
        assert(price>0);
        W sum=0;
        for(unsigned pending=m;pending;pending&=pending-1){
            int j=__builtin_ctz(pending);
            I a=values[m^(1u<<j)];
            if(a==0)continue;
            I end=unit, begin=den;
            if(j && (m>>(j-1)&1)){
                unsigned y=active[x[j-1]];
                if(y&((1u<<(j-1))-1))end=mark(__builtin_popcount(y)+1);
            }
            if(j<n && !(m>>(j+1)&1)){
                unsigned y=active[x[j]];
                unsigned h=__builtin_popcount(y);
                assert(h);
                begin=2*den;
                if(h>1)begin=I(9844)*(h+1)*((y>>(j+1))?mark(h):unit)*(common/h);
            }
            sum+=W(a)*end*begin;
        }
        W div=W(6)*price*den;
        W v=(sum+div-1)/div;
        assert(v<(I(1)<<47));
        values[m]=I(v);
    }
}
