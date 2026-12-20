// Build with g++ -O3 -fopenmp witness.cpp -lgmpxx -lgmp
#include <gmpxx.h>
#include <vector>
#include <cstdio>
#include <cassert>
#include <numeric>
using namespace std;
int main(){
 vector<int> ps;
 vector<bool> isp(400001,true);
 for(int i=2;i<=400000;i++)if(isp[i]){
  ps.push_back(i);
  if(i<640)for(int j=i*i;j<=400000;j+=i)isp[j]=false;
 }
 vector<int> e(271129,-1),base(271129,0);
 #pragma omp parallel for schedule(dynamic,32) num_threads(6)
 for(int k=1;k<271129;k+=2){
  for(int n=0;n<19;n++){
   long long u=((long long)k<<n)+1; bool ok=true;
   for(long long p:ps){
    if(p*p>u)break;
    if(u%p==0){ok=false;break;}
   }
   if(ok){e[k]=n;break;}
  }
  if(e[k]!=-1)continue;
  vector<bool> skip(1025);
  for(int p:ps){
   if(p>2500)break;
   if(p==2)continue;
   int t=k%p;
   if(!t)continue;
   for(int n=1;n<=1024;n++){
    t=(2*t)%p;
    if(t==p-1)skip[n]=true;
   }
  }
  for(int n=19;n<=1024;n++)if(!skip[n]){
   mpz_class z=(mpz_class(k)<<n)+1, exp=z>>1,v;
   for(unsigned a:ps){
    if(a>97)break;
    mpz_class A=a;
    if(mpz_jacobi(A.get_mpz_t(),z.get_mpz_t())!=-1)continue;
    mpz_powm(v.get_mpz_t(),A.get_mpz_t(),exp.get_mpz_t(),z.get_mpz_t());
    if(v==z-1){base[k]=a;e[k]=n;}
    break;
   }
   if(e[k]!=-1)break;
  }
 }
 for(int k=1;k<271129;k+=2)printf("%d %d %d\n",k,e[k],base[k]);
}
