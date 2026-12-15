// Exhaustion up to eight vertices. Relabel to nondecreasing degree first.
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
using namespace std;
int n,U,g[8],d[8],factorial[9]={1,1,2,6,24,120,720,5040,40320};
int bits(int s){return __builtin_popcount(static_cast<unsigned>(s));}
int fst(int s){assert(s);return __builtin_ctz(static_cast<unsigned>(s));}
long long tested, labelled;
int ngh[256],pathEnds[256],alpha[256],cover[256];
int closure(int bit,int mask){
    while(true){
        int next=bit|(ngh[bit]&mask);
        if(next==bit)return bit;
        bit=next;
    }
}
void audit(){
    for(int s=1;s<=U;++s) ngh[s]=ngh[s&(s-1)]|g[fst(s)];
    if(closure(1,U)!=U)return;
    ++tested;
    int mode=1, mult=1, weight=factorial[n], small=0, edges=0;
    for(int i=0;i<n;++i){
        if(i && d[i]==d[i-1])++mult;
        else {weight/=factorial[mult];mult=1;}
        mode=max(mode,mult);
        small+=d[i]<=2;
        edges+=d[i];
    }
    labelled+=weight/factorial[mult];
    edges/=2;
    int radius=n,diameter=0,maxEven=0,sqMax=0,sqPer=0,sqEcc[8],sqDeg[8],triangles=0;
    bool c4=false;
    for(int i=0;i<n;++i){
        int r=0,seen=0,layer=1<<i,even=0,tr=0;
        while(layer){
            if(r%2==0)even+=bits(layer);
            seen|=layer;
            layer=ngh[layer]&~seen;
            if(layer)++r;
        }
        maxEven=max(maxEven,even);radius=min(radius,r);diameter=max(diameter,r);
        sqEcc[i]=(r+1)/2;sqDeg[i]=bits((g[i]|ngh[g[i]])&~(1<<i));
        sqMax=max(sqMax,sqDeg[i]);
        for(int j=0;j<n;++j)if(i!=j){
            int common=bits(g[i]&g[j]);
            if(common>=2)c4=true;
            if(g[i]&(1<<j))tr+=common;
        }
        triangles|=1<<(tr/2);
    }
    for(int i=0;i<n;++i)if(sqEcc[i]==(diameter+1)/2)sqPer=max(sqPer,sqDeg[i]);
    int forest=0,tree=0,bip=0,path=0,kappa=n-1,leaves=2,gamma2=n,total=n;
    for(int s=1;s<=U;++s){
        int k=bits(s),v=fst(s),t=s^(1<<v);
        alpha[s]=max(alpha[t],1+alpha[t&~g[v]]);
        int rest=s,cc=0,twoEdges=0,degMax=0;
        bool isBip=true,twodom=true;
        while(rest){
            int layer=rest&-rest;
            ++cc;
            while(layer){
                if(ngh[layer]&layer)isBip=false;
                rest^=layer;layer=ngh[layer]&rest;
            }
        }
        if(isBip)bip=max(bip,k);
        pathEnds[s]=(k==1?s:0);
        for(int a=s;a;a&=a-1){
            int j=fst(a),z=bits(g[j]&s);
            if(pathEnds[s^(1<<j)]&g[j])pathEnds[s]|=1<<j;
            twoEdges+=z;degMax=max(degMax,z);
        }
        if(twoEdges==2*(k-cc)){
            forest=max(forest,k);
            if(cc==1){
                tree=max(tree,k);
                if(degMax<=2)path=max(path,k);
            }
        }
        if(cc>1)kappa=min(kappa,n-k);
        if((s|ngh[s])==U && cc==1)leaves=max(leaves,n-k);
        if(ngh[s]==U)total=min(total,k);
        for(int a=U^s;a;a&=a-1)if(bits(g[fst(a)]&s)<2){twodom=false;break;}
        if(twodom)gamma2=min(gamma2,k);
    }
    int pc=1;
    if(!pathEnds[U]){
        for(int s=1;s<=U;++s){
            cover[s]=bits(s);
            for(int t=s;t;t=(t-1)&s)
                if(pathEnds[t])cover[s]=min(cover[s],1+cover[s^t]);
        }
        pc=cover[U];
    }
    int localSum=0,ann=0,sum=0;
    for(int i=0;i<n;++i){
        localSum+=alpha[g[i]];
        sum+=d[i];
        if(sum<=edges)ann=i+1;
    }
    auto check=[&](int row,bool ok){
        if(ok)return;
        cerr<<"Failure at "<<row<<", neighborhood masks";
        for(int i=0;i<n;++i)cerr<<' '<<g[i];
        cerr<<'\n';
        std::abort();
    };
    check(667,2*forest>=pc+bip+1);
    check(668,tree*d[0]>=2*radius);
    check(670,n*(path-radius)>=(c4?n:localSum));
    check(674,leaves+bip>=2*alpha[U]+d[1]);
    check(675,leaves+bip>=1+alpha[U]+maxEven);
    check(676,leaves+bip>=sqPer+diameter);
    check(677,leaves+bip>=sqMax+2*((radius+1)/2));
    check(678,maxEven>1+d[1]||pathEnds[U]);
    check(679,leaves+1>2*d[1]||pathEnds[U]);
    check(680,tree-2>kappa||pathEnds[U]);
    if(n>2){
        check(681,total<=ann+(!c4));
        check(683,2*gamma2<=2*n-bits(triangles));
        if(n%4==0)check(684,gamma2<=mode*(d[n/4-1]+small)-1);
        check(686,gamma2<=mode*(d[(n+3)/4-1]+small)-1);
    }
}
void generate(int i,int previous){
    if(i==n){audit();return;}
    const int later=U&~((1<<(i+1))-1);
    for(int subset=later;;subset=(subset-1)&later){
        int deg=bits(g[i])+bits(subset);
        if(deg>=previous){
            d[i]=deg;g[i]^=subset;
            for(int s=subset;s;s&=s-1)g[fst(s)]^=1<<i;
            generate(i+1,deg);
            for(int s=subset;s;s&=s-1)g[fst(s)]^=1<<i;
            g[i]^=subset;
        }
        if(!subset)break;
    }
}
int main(){
    const long long expect[]={0,1,1,4,38,728,26704,1866256,251548592};
    for(n=2;n<=8;++n){
        U=(1<<n)-1;tested=labelled=0;generate(0,1);
        cout<<n<<" vertices, "<<tested<<" degree-ordered graphs, "<<labelled<<" labelled"<<endl;
        assert(labelled==expect[n]);
    }
}
