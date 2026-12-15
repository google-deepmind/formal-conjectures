// Green 28. Each bit i denotes an occupied label or sum i.
#include <cstdint>
#include <cstdlib>
#include <iostream>
using mask = std::uint64_t;
static mask sums(mask x,mask y){
    mask r=0;
    for (;x;x&=x-1) r |= y << __builtin_ctzll(x);
    return r;
}
int main(int argc,char **argv){
    const int limit=argc==1?25:std::atoi(argv[1]);
    if(limit<4 || limit>36) return 2;
    for(int n=4;n<=limit;++n){
        mask count=0,passed=0;
        for(int a=2;a<=n/2;++a){
            int b=n-a;
            for(mask s=(mask(1)<<a)+1;s<(mask(2)<<a);s+=2){
                for(mask t=a==b?s:(mask(1)<<b)+1;t<(mask(2)<<b);t+=2){
                    ++count;
                    mask seen=t, multi=0;
                    for(mask z=s-1;z;z&=z-1){
                        mask v=t<<__builtin_ctzll(z);
                        multi |= seen & v;
                        seen |= v;
                    }
                    if(!multi || ((multi>>a)&1) || ((multi>>b)&1)) continue;
                    if(((multi^(multi>>b))&s) || ((multi^(multi>>a))&t)) continue;
                    if(sums(s&~multi,t&~multi)!=(seen&~multi)) continue;
                    ++passed;
                    std::cout<<"candidate "<<a<<" "<<b<<" "<<s<<" "<<t<<" "<<seen<<"\n";
                }
            }
        }
        std::cout<<"degree "<<n<<" tested "<<count<<" candidates "<<passed<<std::endl;
    }
}
