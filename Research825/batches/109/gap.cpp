#include <gmpxx.h>
#include <vector>
#include <iostream>
using namespace std;
int main(){
 vector<int> K; int a;
 while(cin>>a)if(a!=78557)K.push_back(a);
 vector<int> answer(K.size(),-1);
 mpz_class M=1;
 for(int i=1;i<=65536;i++)mpz_lcm_ui(M.get_mpz_t(),M.get_mpz_t(),i);
 mpz_class L=1;
 for(int i=1;i<=512;i++){mpz_lcm_ui(L.get_mpz_t(),L.get_mpz_t(),i);M*=L;}
 #pragma omp parallel for schedule(dynamic,1) num_threads(6)
 for(int i=0;i<(int)K.size();i++){
    mpz_class x=K[i],z,v;
    for(int j=0;j<4096;j++,x*=2){
       z=x+1;
       if(mpz_gcd_ui(nullptr,z.get_mpz_t(),3UL*5*7*11*13*17*19*23*29*31*37*41*43)>1)continue;
       mpz_class A=2;
       mpz_powm(v.get_mpz_t(),A.get_mpz_t(),M.get_mpz_t(),z.get_mpz_t());
       v-=1;
       if(gcd(v,z)==1){answer[i]=j;break;}
    }
 }
 for(int i=0;i<(int)K.size();i++)cout<<K[i]<<" "<<answer[i]<<"\n";
}
