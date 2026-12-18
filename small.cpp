// Exhaustive check for c < 2^64, R <= 2642245, c >= R^3.
// Compile with g++ -std=c++17 -O3 small.cpp -o small.exe
// All arithmetic on candidates is unsigned; test overflow before adding/multiplying.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;
using I = std::uint32_t;
using List = std::vector<U>;
static_assert(std::numeric_limits<U>::digits == 64);
static std::vector<I> primes(I cap) {
    std::vector<I> out;
    std::vector<bool> composite(cap+1);
    for (I i=2; i<=cap; ++i) {
        if (composite[i]) continue;
        out.push_back(i);
        if (i<=cap/i)
            for (I k=i*i;k<=cap;k+=i) composite[k]=true;
    }
    return out;
}
static I radical(U n, I cap, const std::vector<I>& ps) {
    I r=1;
    for (I p : ps) {
        if (n==1) return r;
        if (U(r)*p>cap) return 0;
        if (U(p)*p>n) return n<=cap/r ? I(n*r) : 0;
        if (n%p==0) {
            r*=p;
            do { n/=p; } while (n%p==0);
        }
    }
    return n==1 ? r : 0;
}
static List with_support(I r, U max_n, const std::vector<I>& ps) {
    List v{1};
    for (I p:ps) {
        if (p>r) break;
        if (r%p) continue;
        if (r%(U(p)*p)==0) return {};
        List w;
        for (U x:v) {
            while (x<=max_n/p) {
                x*=p;
                w.push_back(x);
            }
        }
        v.swap(w);
    }
    return v;
}
struct Count { U pairs=0, tests=0, hits=0; };
static U cube(U x) {return x*x*x;}
static Count run(int bits,I cap, int power=3) {
    if (cap>2642245 || power<1 || power>3 || bits>64 || bits<=0)
        throw std::invalid_argument("out of range");
    const U top = bits==64 ? ~U(0) : (U(1)<<bits)-1;
    auto bound=[power](U r)->U {
        return power==3 ? cube(r) : (power==2 ? r*r : r);
    };
    const auto ps=primes(cap);
    std::vector<List> values(1);
    for (I i=1; U(i)*i<=cap; ++i) values.push_back(with_support(i,top,ps));
    Count out;
    for (I r=1;r<values.size();++r) {
        if (values[r].empty()) continue;
        for (I t=r;U(r)*t*t<=cap;++t) {
            if (values[t].empty() || std::gcd(r,t)!=1) continue;
            const I rt=r*t, limit=cap/rt;
            const U lower=bound(U(rt)*t);
            out.pairs+=U(values[r].size())*values[t].size();
            for (U x:values[r]) for (U y:values[t]) {
                auto inspect=[&](U z,U c) {
                    if (z==0 || c<lower) return;
                    ++out.tests;
                    I u=radical(z,limit,ps);
                    if (u>=t && c>=bound(U(rt)*u)) {
                        ++out.hits;
                        if (bits>=16 && out.hits<16)
                            std::cout<<"candidate "<<x<<" "<<y<<" "<<z<<" R="<<rt*u<<"\n";
                    }
                };
                if (x<=top-y) inspect(x+y,x+y);
                inspect(x>y?x-y:y-x,std::max(x,y));
            }
        }
    }
    std::cout<<"bits="<<bits<<" cap="<<cap<<" power="<<power
             <<" pairs="<<out.pairs<<" tests="<<out.tests<<" hits="<<out.hits<<std::endl;
    return out;
}
int main() {
    auto smoke=run(8,100,1);
    if (smoke.hits!=9) return 1;
    auto prior=run(49,10553);
    if (prior.pairs!=1336580 || prior.tests!=1752683 || prior.hits!=0) return 2;
    if(!(cube(2642245)<std::numeric_limits<U>::max())) return 4;
    auto full=run(64,2642245);
    if (full.hits!=0 || full.pairs!=501840487 || full.tests!=292490419) return 3;
    return 0;
}
