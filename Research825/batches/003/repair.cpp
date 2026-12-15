// Exact search. Budget counts only omitted seed reds. No limit on added reds.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using Edge = array<int,3>;
struct Search {
    int n, r;
    vector<int> seed, red, points;
    vector<pair<int,int>> blue;
    uint64_t nodes = 0, choices = 0;
    Search(const string &s,int k):n(int(s.size())),r(k),seed(n),red(n) {
        for(int i=0;i<n;++i) {
            assert(s[i]=='0'||s[i]=='1');
            if(s[i]=='1') { seed[i]=red[i]=1; points.push_back(i); }
        }
        // Group by initial red count, so fragile long APs come first.
        vector<vector<pair<int,int>>> group(r+1);
        for(int d=1; (r-1)*d<n; ++d)
            for(int a=0; a+(r-1)*d<n; ++a) {
                int t=0;
                for(int j=0;j<r;++j) t+=red[a+d*j];
                group[t].emplace_back(a,d);
            }
        for(auto &g:group) blue.insert(blue.end(),g.begin(),g.end());
    }
    bool run(int b) {
        vector<Edge> e;
        for(int x:points) for(int y:points)
            if(x<y && 2*y-x<n && red[2*y-x]) e.push_back({x,y,2*y-x});
        return hit(e,0,b);
    }
    bool hit(const vector<Edge> &e,size_t i,int b) {
        ++nodes;
        for(;i<e.size();++i) {
            auto t=e[i];
            if(!(red[t[0]] && red[t[1]] && red[t[2]])) continue;
            if(!b) return false;
            for(int x:t) if(seed[x]) {
                red[x]=0;
                if(hit(e,i+1,b-1)) return true;
                red[x]=1;
            }
            return false;
        }
        ++choices;
        for(auto [a,d]:blue) {
            int j=0;
            while(j<r && !red[a+j*d]) ++j;
            if(j<r) continue;
            for(j=0;j<r;++j) {
                int x=a+j*d;
                if(seed[x]) continue; // removed seeds are committed blue
                vector<Edge> delta;
                // y,z are the two other points. Use y<z to avoid duplicates.
                for(int y:points) if(red[y]) {
                    auto add=[&](int z) {
                        if(y<z && z<n && red[z]) delta.push_back({x,y,z});
                    };
                    add(2*y-x);
                    add(2*x-y);
                    if((x+y)%2==0) add((x+y)/2);
                }
                red[x]=1;
                points.push_back(x);
                if(hit(delta,0,b)) return true;
                points.pop_back();
                red[x]=0;
            }
            return false;
        }
        return true;
    }
};
static void test() {
    int cases=0;
    for(int n=3;n<=10;++n) for(int r:{3,4,5}) {
        vector<int> good;
        for(int m=0;m<(1<<n);++m) {
            bool ok=true;
            for(int a=0;a<n;++a) for(int d=1;a+2*d<n;++d) {
                auto bit=[&](int j){return (m>>(a+j*d))&1;};
                if(bit(0)&&bit(1)&&bit(2)) ok=false;
                if(a+(r-1)*d>=n) continue;
                int t=0;
                for(int j=0;j<r;++j) t+=bit(j);
                if(!t) ok=false;
            }
            if(ok) good.push_back(m);
        }
        for(int s=0;s<(1<<n);++s) for(int b=0;b<=3;++b) {
            string word(n,'0');
            for(int j=0;j<n;++j) if((s>>j)&1) word[j]='1';
            bool exists=false;
            for(int m:good) {
                int lost=0;
                for(int j=0;j<n;++j) lost+=((s&~m)>>j)&1;
                if(lost<=b) exists=true;
            }
            Search solver(word,r);
            assert(solver.run(b)==exists);
            ++cases;
        }
    }
    cout<<"Brute-force comparisons passed: "<<cases<<endl;
}
int main(int argc,char **argv) {
    assert(argc==3);
    int endBudget=stoi(argv[1]), innerBudget=stoi(argv[2]);
    assert(endBudget>=0 && innerBudget>=0);
    test();
    int n,r,rows=0;
    string s;
    while(cin>>n>>r>>s) {
        assert(r==23+rows && int(s.size())==n-1);
        ++rows;
        for(bool outer:{true,false}) {
            int b=outer?endBudget:innerBudget;
            uint64_t nodes=0, choices=0;
            int slots=0;
            for(int i=0;i<n;++i) if((i==0||i==n-1)==outer) {
                Search solver(s.substr(0,i)+"0"+s.substr(i),r);
                if(solver.run(b)) {
                    cerr<<"Candidate r="<<r<<" gap="<<i<<endl;
                    for(int bit:solver.red) cerr<<bit;
                    cerr<<endl;
                    return 1;
                }
                ++slots;
                nodes+=solver.nodes;
                choices+=solver.choices;
            }
            cout<<r<<" "<<(outer?"end":"inside")<<" slots "<<slots<<" budget "<<b
                <<" nodes "<<nodes<<" triple-free "<<choices<<" excluded"<<endl;
        }
    }
    assert(rows==5);
}
