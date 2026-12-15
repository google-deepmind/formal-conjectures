// Exact slice enumeration for restricted ternary progressions.
// See 023.md for the two different symmetry reductions.
#ifdef NDEBUG
#error Enable assertions for this replay
#endif
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <cassert>
using namespace std;
using U=unsigned;
int add(int x,int y,int t){
 int z=0;
 for(int a:{1,3,9}) z+=a*((x/a+t*(y/a))%3);
 return z;
}
vector<int> D{0,1,3,4,9,10,12,13};
vector<U> e[27],B[28];
void visit(int i,U m,int s){
 if(i==27){B[s].push_back(m);return;}
 visit(i+1,m,s);
 for(U b:e[i]) if((b&m)==b)return;
 visit(i+1,m|(1u<<i),s+1);
}
U shift(U m,int d,int t){
 U z=0;
 for(int x=0;x<27;x++)if(m>>x&1)z|=1u<<add(x,d,t);
 return z;
}
using Row=array<U,8>;
vector<Row> R[28];
using T=array<U,3>;
T move4(T u,int d,int t){
 T z{};
 for(int i=0;i<3;i++)z[(i+t*(d/27))%3]=shift(u[i],d%27,t);
 return z;
}
int main(){
 vector<T> four;
 for(int d:D)if(d) for(int x=0;x<27;x++){
  int y=add(x,d,1),z=add(x,d,2);
  if(x>y&&x>z)e[x].push_back((1u<<y)|(1u<<z));
 }
 visit(0,0,0);
 for(auto &v:B)sort(v.begin(),v.end());
 assert(B[14].size()==27);
 for(int i=15;i<28;i++)assert(B[i].empty());
 for(int i=0;i<28;i++)cout<<i<<" "<<B[i].size()<<endl;
 for(int i=10;i<=14;i++)for(U b:B[i]){
  Row x;
  for(int j=0;j<8;j++)x[j]=shift(b,D[j],1);
  R[i].push_back(x);
 }
 // Choose two largest slices. x[0] is the unshifted second slice.
 for(int a=14;a>=12;a--)for(int b=a;b*2+a>=36;b--){
 long long count=0;int best=0;
 long long extremal=0;
 for(U A:B[a]){
  Row y;
  for(int j=0;j<8;j++)y[j]=shift(A,D[j],2);
  for(auto &x:R[b]){
   U mask=0;
   for(int j=0;j<8;j++)mask|=x[j]&y[j];
   int c=27-__builtin_popcount(mask);
   best=max(best,c);
   if(c+a+b>=36){
    count++;
    if(a>12){cerr<<"unexpected";return 1;}
    U avail=((1u<<27)-1)^mask;
    for(U z=avail;z;z=(z-1)&avail)
     if(__builtin_popcount(z)==12 && binary_search(B[12].begin(),B[12].end(),z)){
       extremal++; four.push_back({A,x[0],z});
     }
   }
  }
 }
 cout<<a<<" "<<b<<" best "<<best<<" count "<<count<<" extremal "<<extremal<<endl;
 }
 // Use translations and coordinate permutations to reduce the first slice.
 sort(four.begin(),four.end());
 assert(four.size()==22680 && adjacent_find(four.begin(),four.end())==four.end());
 vector<T> reps;
 for(const auto &u:four){
    bool first=true;
    array<int,4> p{1,3,9,27};
    do {
      T z{};
      for(int i=0;i<81;i++)if(u[i/27]>>(i%27)&1){
        int j=0;
        for(int k=3;k>=0;k--)j=j*3+i/p[k]%3;
        z[j/27]|=1u<<(j%27);
      }
      for(int i=0;i<81;i++)if(move4(z,i,1)<u){first=false;break;}
    }while(first && next_permutation(p.begin(),p.end()));
    if(first)reps.push_back(u);
 }
 cout<<"4D representatives "<<reps.size()<<endl;
 vector<array<T,16>> seconds;
 for(auto &b:four){
  array<T,16> x;
  for(int j=0;j<16;j++)x[j]=move4(b,D[j%8]+27*(j/8),1);
  seconds.push_back(x);
 }
 int best5=0,large=0;
 for(auto &a:reps){
  array<T,16> y;
  for(int j=0;j<16;j++)y[j]=move4(a,D[j%8]+27*(j/8),2);
  for(auto &x:seconds){
   T blocked{};
   for(int j=0;j<16;j++)for(int k=0;k<3;k++)blocked[k]|=x[j][k]&y[j][k];
   int c=0;
   for(U m:blocked)c+=min(14,27-__builtin_popcount(m));
   best5=max(best5,c);
   if(c>=35)large++;
  }
 }
 assert(reps.size()==89 && best5==18 && large==0);
 cout<<"5D third slice bound "<<best5<<" pairs allowing 35 by size "<<large<<endl;
}
