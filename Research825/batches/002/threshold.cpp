#include <algorithm>
#include <cstdio>
#include <cstdint>
using namespace std;
constexpr int K=22, N=464;
int deadline[23][23], points[500], need[500];
bool red[500];
uint64_t nodes;
int n;
// Each entry must be proved from the earlier entries alone.
constexpr int lengths[]={0,22,43,65,76,89,109,128,132,151,160,175,183,196,212,220,232};
int active;

// deadline[d][r] is the first end of a blue 22-run after the latest red
// of residue r mod d, assuming all still unassigned positions are blue.
// We maintain last < deadline[d][r] for all progressions under consideration.
bool search(int last,int used,int budget){
  ++nodes;
  int lim=n+1;
  for(int d=1;d*(K-1)<n;d++){
    int cost=0;
    for(int r=0;r<d;r++){
      int v=deadline[d][r];
      lim=min(lim,v);
      if(v<=n) cost+=1+(n-v)/(K*d);
    }
    if(cost>budget) return false;
  }
  if(lim>n) return true;
  if(!budget) return false;
  // Between any earlier point and the next red, every shorter
  // interval bound already proved applies to the intervening reds.
  for(int j=0;j<=used;j++){
    int t=used-j+1;
    if(t<active) lim=min(lim,(j?points[j-1]:0)+lengths[t]);
  }
  for(int x=lim;x>last;x--){
    if(need[n-x]>=budget) break;
    bool ok=true;
    for(int i=used-1;i>=0;i--){
      int z=2*points[i]-x;
      if(z<=0) break;
      if(red[z]) {ok=false;break;}
    }
    if(!ok) continue;
    int old[23];
    for(int d=1;d*(K-1)<n;d++){
      old[d]=deadline[d][x%d];
      deadline[d][x%d]=x+K*d;
    }
    red[x]=true;
    points[used]=x;
    bool found=search(x,used+1,budget-1);
    red[x]=false;
    for(int d=1;d*(K-1)<n;d++) deadline[d][x%d]=old[d];
    if(found) return true;
  }
  return false;
}
int main(){
  for(active=1;active<int(sizeof(lengths)/sizeof(int));active++){
    n=lengths[active];
    for(int d=1;d*(K-1)<n;d++)
      for(int r=0;r<d;r++) deadline[d][r]=(r?r:d)+(K-1)*d;
    nodes=0;
    if(search(0,0,active-1)){
      printf("Unproved threshold at %d\n",n);
      return 1;
    }
    for(int i=n;i<=N;i++) need[i]=active;
    printf("Length %d requires at least %d reds (%llu nodes)\n",n,active,(unsigned long long)nodes);
    fflush(stdout);
  }
  printf("Two disjoint halves require at least %d reds on [464].\n", 2*need[232]);
}
