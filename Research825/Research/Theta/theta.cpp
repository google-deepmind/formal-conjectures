// Exact tests of entries 750-753. All intermediates fit int64 for p <= 20000.
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#include <utility>
using Z = std::int64_t;

// Sum floor((a*i+b)/m) for 0 <= i < n. Arguments are nonnegative, m > 0.
Z floors(Z n, Z m, Z a, Z b) {
    Z total = 0;
    while (true) {
        total += (a/m) * (n*(n-1)/2) + (b/m) * n;
        a %= m;
        b %= m;
        const Z y = a*n + b;
        if (y < m) return total;
        n = y/m;
        b = y%m;
        std::swap(a,m);
    }
}
Z theta(Z p) {
    Z s=0;
    for (Z j=1; j<p; j+=2)
        s += p-1 - 2*floors(p,p,j,0) + 4*floors(p,2*p,j,0);
    return s;
}
Z original(Z p) {
    Z s=0;
    for (Z j=1; j<p; ++j)
        for (Z h=1; h<p; ++h)
            s += ((j+1+h*j/p)%2==0) ? 1 : -1;
    return s;
}
int main() {
    constexpr int limit=20000;
    std::vector<bool> prime(limit+1,true);
    for (int i=2;i*i<=limit;++i)
        if (prime[i]) for (int j=i*i;j<=limit;j+=i) prime[j]=false;
    Z cutoff[4]={2,5,233,3119};
    Z minGap[4], at[4]={}, tested[4]={}, lastFail[4]={};
    for (Z &v:minGap) v=std::numeric_limits<Z>::max();
    int direct=0;
    for (Z p=3;p<=limit;p+=2) if(prime[p]) {
        Z s=theta(p);
        if(p<=257){assert(s==original(p));++direct;}
        for(int j=0;j<=3;++j) {
            Z gap=s-j*p;
            if(gap<=0) lastFail[j]=p;
            if(p<=cutoff[j]) continue;
            ++tested[j];
            if (gap<minGap[j]) {minGap[j]=gap;at[j]=p;}
            assert(gap>0);
        }
    }
    std::cout<<"Inclusive limit "<<limit<<", direct checks "<<direct<<"\n";
    for(int j=0;j<=3;++j)
        std::cout<<750+j<<" tests "<<tested[j]<<" smallest positive gap "<<minGap[j]
                 <<" at "<<at[j]<<" last exception before cutoff inclusive "<<lastFail[j]<<"\n";
}
