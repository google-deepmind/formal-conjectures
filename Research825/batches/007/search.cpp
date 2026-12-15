// Enumerate necessary support patterns for Green 28. Bits encode exponents.
#include <cstdint>
#include <cstdlib>
#include <iostream>
using M = std::uint64_t;
struct Search {
    int a,b;
    M s, nodes=0, passed=0;
    void visit(int j,M t,M u,M v,M seen,M multi,M unit) {
        ++nodes;
        if(j>=a && s==u) return; // once all small-side weights are units, division forces fairness
        if(j==b){
            if (a==b && s>t) return;
            if ((seen&~multi)!=unit) return;
            ++passed;
            std::cout<<"candidate "<<a<<" "<<b<<" "<<s<<" "<<t<<" "<<seen<<"\n";
            return;
        }
        M bit=M(1)<<j;
        // Leave label j absent. If the short factor has label j it is
        // a unit exactly when total j now has a single representation.
        M sole=((seen&~multi)&bit);
        M addU=(sole&s)?(v<<j):0;
        if(!(addU&multi) && (!sole || (s&bit) || (unit&bit)))
            visit(j+1,t,u|(sole&s),v,seen,multi,unit|addU);
        // Insert j. If no pair reached j before, the new label is a unit.
        // Otherwise new labels at j on either side must be fractional.
        M shift=s<<j;
        M collisions=multi|(seen&shift);
        M addV=(seen&bit)?0:(u<<j);
        if(!((unit|addV)&collisions))
            visit(j+1,t|bit,u,v|((seen&bit)?0:bit),seen|shift,collisions,unit|addV);
    }
    void run(int n){
        for(a=2;a<=n/2;++a){
            b=n-a;
            if(a==b) continue; // two different unit pairs at the middle
            M u=(M(1)<<a)|1, v=(M(1)<<b)|1;
            for(s=u+2;s<(M(2)<<a);s+=2)
                visit(1,v,u,v,s|(s<<b),0,u|(u<<b));
        }
        std::cout<<"degree "<<n<<" visited "<<nodes<<" candidates "<<passed<<std::endl;
    }
};
int main(int argc,char **argv){
    const int limit=argc==1?30:std::atoi(argv[1]);
    if(limit<4 || limit>55) return 2;
    for(int n=4;n<=limit;++n) Search{}.run(n);
}
