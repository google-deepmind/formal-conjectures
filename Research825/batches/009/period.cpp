// ID 050. Work modulo simultaneous translation of all starting classes.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;

struct Sweep {
    int N, L=1, slope=0, count=0;
    vector<int> b, base, unrestricted;
    explicit Sweep(int n):N(n),b(n+1) {
        for(int d=1;d<=N;++d) L=lcm(L,d);
        for(int t=0;t<L;++t) {
            int d=N;
            while(t%d) --d;
            slope+=d;
        }
        base.assign(L,100000000);
        unrestricted=base;
    }
    void visit(int d,int fixed) {
        if(d<=N) {
            // Previous choices allow translations by multiples of fixed.
            for(int j=0;j<gcd(fixed,d);++j) {
                b[d]=j;
                visit(d+1,lcm(fixed,d));
            }
            return;
        }
        ++count;
        assert(N>=1 && N<=10);
        vector<int> pos[11];
        int s=0;
        for(int t=0;t<L;++t) {
            int i=N;
            while(t%i!=b[i]) --i;
            pos[i].push_back(t/i);
            s+=i;
        }
        assert(s>=slope);
        // The minimum intercept lies between r*s/L - L and the rotation mean r*s/L.
        if(2*(s-slope)>L) return;
        vector<int> offset(L);
        for(int i=1;i<=N;++i) {
            auto &a=pos[i];
            int m=int(a.size()), len=L/i;
            if(!m) continue;
            for(int j=0;j<m;++j) a.push_back(a[j]+len);
            vector<int> cost(len);
            int r=0;
            for(int j=0;j<m;++j) {
                int span=0;
                for(int l=0;l<m;++l) span=max(span,a[l+j+1]-a[l]);
                // Longest interval with at most j ones has length span-1.
                while(r<span) cost[r++]=j;
            }
            assert(r==len);
            for(int t=0;t<L;++t) offset[t]+=(t/len)*m+cost[t%len];
        }
        for(int r=0;r<L;++r) {
            if(s==slope) base[r]=min(base[r],offset[r]);
            unrestricted[r]=min(unrestricted[r],offset[r]+2*(s-slope));
        }
    }
    void run() {
        visit(1,1);
        int fact=1;
        for(int i=1;i<=N;++i) fact*=i;
        assert(count*L==fact);
        int bad=0;
        for(int r=0;r<L;++r) bad+=(base[r]!=unrestricted[r]);
        cout<<"N L orbits increment mismatches-at-h2 "<<N<<" "<<L<<" "<<count<<" "<<slope<<" "<<bad<<endl;
        if(N<=6) {
            cout<<"offsets";
            for(int v:base) cout<<" "<<v;
            cout<<endl;
        }
    }
};
int main(){
    for(int n=1;n<=10;++n) Sweep(n).run();
}
