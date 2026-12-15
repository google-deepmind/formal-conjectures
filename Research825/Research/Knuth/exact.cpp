// Exact market enumeration for entries 259-261, n <= 4.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Z = std::int64_t;
using Row = std::array<int,4>;
using Orders = std::array<Row,4>;
struct Market {
    int n;
    Orders rank{};
    Row held{}, used{};
    Z total=0, mass=0;

    // Each prefix stands for 'weight' equally likely complete profiles.
    void visit(int depth, Z weight, int free) {
        if (!free) {
            total += depth*weight;
            mass += weight;
            return;
        }
        int m=0;
        while (!(free & (1<<m))) ++m;
        const int remaining=n-__builtin_popcount(static_cast<unsigned>(used[m]));
        assert(remaining>0 && weight%remaining==0);
        for(int w=0;w<n;++w) if (!(used[m] & (1<<w))) {
            used[m] |= 1<<w;
            const int old=held[w];
            int next=free;
            if(old<0 || rank[w][m]<rank[w][old]) {
                held[w]=m;
                next ^= 1<<m;
                if(old>=0) next |= 1<<old;
            }
            visit(depth+1,weight/remaining,next);
            held[w]=old;
            used[m] ^= 1<<w;
        }
    }
    Z sum(const Orders &o, Z denom) {
        for(int w=0;w<n;++w) for(int i=0;i<n;++i) rank[w][o[w][i]]=i;
        held.fill(-1); used.fill(0); total=mass=0;
        visit(0,denom,(1<<n)-1);
        assert(mass==denom);
        return total;
    }
};
void run(int n) {
    std::vector<Row> perm;
    Row row{};
    std::iota(row.begin(),row.begin()+n,0);
    do {perm.push_back(row);} while(std::next_permutation(row.begin(),row.begin()+n));
    Z denom=1;
    for(int i=0;i<n;++i) denom*=perm.size();
    Z minExpected=0;
    for(int i=1;i<=n;++i) minExpected+=(n+1)*(denom/i);
    minExpected-=n*denom;

    Orders cyclic{}, cur{};
    for(int w=0;w<n;++w) for(int i=0;i<n;++i) cyclic[w][i]=(w+i)%n;
    Market market{n};
    Z maxExpected=market.sum(cyclic,denom);
    int count=0,maxCount=0,minCount=0;
    cur[0]=perm[0];
    auto enumerate = [&](auto &self,int w,int start)->void {
        if(w<n) {
            for(int i=start;i<(int)perm.size();++i) {
                cur.at(w)=perm.at(i);
                self(self,w+1,i);
            }
            return;
        }
        ++count;
        const Z s=market.sum(cur,denom);
        assert(minExpected<=s && s<=maxExpected);
        minCount+=(s==minExpected);
        maxCount+=(s==maxExpected);
        if(n>=3) assert((s==maxExpected)==(cur==cyclic));
    };
    enumerate(enumerate,1,0);
    assert(maxCount>=1 && minCount>=1);
    auto printRatio=[&](Z s){Z g=std::gcd(s,denom); std::cout<<s/g<<"/"<<denom/g;};
    std::cout<<"n = "<<n<<", normalized profiles "<<count<<", completions "<<denom<<", min ";
    printRatio(minExpected);
    std::cout<<" ("<<minCount<<" profiles), max ";
    printRatio(maxExpected);
    std::cout<<" ("<<maxCount<<" profiles)\n";
}
int main(){for(int n=1;n<=4;++n) run(n);}
