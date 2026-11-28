// Output all primes r in [lo,hi] not certified by a nonempty old block
// with candidate Q=1+phi(k)*(r-1)<2^61. A Lucas order certificate uses
// the complete factorization of Q-1. Failed or omitted tests only retain r.
// Compile: c++ -std=c++17 -O3 double_squarefree_seconds.cpp -o double_seconds
// Run: ./double_seconds 24860399 687830866 > double_squarefree_seconds.txt
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64=uint64_t;
using u32=uint32_t;
using u128=__uint128_t;
constexpr u64 largest=(u64{1}<<61)-1;
const unsigned old[]={3,5,17,47,347,1187,1367,5387};
const unsigned base_basis[]={2,23,173,593,683,2693};
constexpr unsigned small[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
struct Block { u64 c; std::vector<unsigned> factors; };

struct Mont {
    u64 q, minus_inverse, one;
    explicit Mont(u64 q_): q(q_), minus_inverse(q) {
        for (int j=0;j<6;++j) minus_inverse*=2-q*minus_inverse;
        minus_inverse=0-minus_inverse;
        one=(u128{1}<<64)%q;
    }
    u64 multiply(u64 a,u64 b) const {
        u128 t=u128(a)*b;
        u64 s=u64(t)*minus_inverse;
        u64 v=(t>>64)+((u128(s)*q)>>64)+(u64(t)!=0);
        return v>=q ? v-q : v;
    }
    u64 power(unsigned base,u64 e) const {
        u64 b=base<=7 ? one*base : u64(u128(one)*base%q);
        if (b>=q) b%=q;
        u64 v=one;
        while(e) {
            if(e&1) v=multiply(v,b);
            e>>=1;
            if(e) b=multiply(b,b);
        }
        return v;
    }
};

// A modest fixed base limit suffices for the fast pass. Checking every composite
// left over is unnecessary; the Python refinement checks all survivors.
bool prime_lucas(u64 q, const std::vector<unsigned>& fs, const Block& block, unsigned base_limit) {
    for(unsigned l:small) if(q%l==0) return q==l;
    Mont m(q);
    if(m.power(2,q-1)!=m.one) return false;
    std::array<unsigned,18> todo{};
    int n=0;
    for(auto f:fs) todo[n++]=f;
    for(auto f:block.factors)
        if(std::find(todo.begin(),todo.begin()+n,f)==todo.begin()+n) todo[n++]=f;
    for(unsigned base=2; base<=base_limit && n; ++base) {
        if(base!=2 && m.power(base,q-1)!=m.one) return false;
        int j=0;
        for(int k=0;k<n;++k) {
            u64 t=m.power(base,(q-1)/todo[k]);
            // gcd(t-R,q) agrees with gcd(b^e-1,q) because gcd(R,q)=1.
            u64 diff=t>=m.one?t-m.one:m.one-t;
            if(std::gcd(diff,q)!=1) todo[j++]=todo[k];
        }
        n=j;
    }
    return n==0;
}

int main(int argc,char**argv) {
    if(argc!=3 && argc!=4) return 1;
    FILE* previous=argc==4 ? std::fopen(argv[3],"r") : nullptr;
    if(argc==4 && !previous) return 1;
    unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
    if(lo<=5387 || hi<lo || hi>=2000000000u) return 1;
    std::vector<Block> blocks;
    for(unsigned mask=1;mask<256;++mask) {
        u64 c=1;
        for(int i=0;i<8;++i) if((mask>>i)&1) c*=old[i]-1;
        Block item{c,{}};
        u64 unaccounted=c;
        for(auto b:base_basis) {
            if(c%b) continue;
            item.factors.push_back(b);
            do unaccounted/=b; while(unaccounted%b==0);
        }
        if(unaccounted!=1) throw std::logic_error("incorrect old factor basis");
        blocks.push_back(item);
    }
    std::sort(blocks.begin(),blocks.end(),[](const auto&a,const auto&b){return a.c<b.c;});
    std::vector<bool> composite((hi>>1)+1);
    composite[0]=true;
    std::vector<uint16_t> spf((hi>>2)+1);
    for(unsigned f=3;u64(f)*f<=hi;f+=2) {
        if(composite[f>>1]) continue;
        for(u64 j=u64(f)*f;j<=hi;j+=2*f) composite[j>>1]=true;
        for(u64 j=u64(f)*f;j<=hi/2;j+=2*f) if(!spf[j>>1]) spf[j>>1]=f;
    }
    unsigned seen=0,kept=0;
    std::vector<unsigned> fs;
    fs.reserve(18);
    unsigned next=lo|1u;
    while(true) {
        unsigned r;
        if(previous) {
            if(std::fscanf(previous,"%u",&r)!=1) break;
            if(r<lo || r>hi || !(r&1) || composite[r>>1]) return 1;
        } else {
            if(next>hi) break;
            r=next;
            next+=2;
            if(composite[r>>1]) continue;
        }
        fs.clear();
        fs.push_back(2);
        unsigned t=r-1;
        while(!(t&1)) t/=2;
        while(t>1) {
            unsigned f=spf[t>>1];
            if(!f) { fs.push_back(t); break; }
            fs.push_back(f);
            do t/=f; while(t%f==0);
        }
        bool found=false;
        for(const auto& block:blocks) {
            if(block.c>(largest-1)/(r-1)) break;
            u64 q=1+block.c*(r-1);
            if(prime_lucas(q,fs,block,previous ? 60 : 7)) {found=true; break;}
        }
        if(!found) {std::printf("%u\n",r); ++kept;}
        if(++seen%2000000==0) {
            std::fflush(stdout);
            std::fprintf(stderr,"%u primes through %u, residual %u\n",seen,r,kept);
        }
    }
    std::fprintf(stderr,"%u primes in [%u,%u], residual %u\n",seen,lo,hi,kept);
}
