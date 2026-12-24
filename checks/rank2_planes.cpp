// Rank-two step of the norm bound (paper, "Dimension two"), enumerated from scratch.
//
// A coordinate-free 2-torus W in T^8 with ML(W) < 3/23 has two distinct repeat
// lines, and every coordinate-free repeat line of W has seven distinct absolute
// speeds forming a multiple of U_1, U_2 or U_3. So W is spanned by q = (U_i, r)
// and a signed permutation v of (U_j, s), normalized by v_1 > 0. This program
// runs over all such pairs, keeps those whose eight rows are distinct up to sign
// and whose coordinate-free repeat lines ALL normalize to some U_i, and checks
// that each survivor is a product T_{U_i} x T containing a signed triple.
//
// Expected: 1,137,991,680 pairs, 1,117,670,400 with distinct rows, 546 survivors.
// These agree with 21 x (54,190,080 / 53,222,400 / 26) in the proof of
// Theorem 15.4 of arXiv:2610.40694v3, whose program was not used here.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <numeric>
#include <set>
#include <thread>
#include <vector>
using namespace std;
const int U[3][7]={{1,2,3,4,5,6,7},{1,2,3,4,5,7,12},{1,4,5,6,7,11,13}};
unsigned MU[3];
atomic<long long> tot{0},distinctc{0},pass{0},prod{0},noTriple{0}; mutex mx; set<array<int,16>> bad;
static inline bool lineok(const int*q,const int*v,int i,int j,int e,bool&cf){
 int a=q[i]+e*q[j],b=v[i]+e*v[j];int d[8],mn=1<<30;cf=true;
 for(int k=0;k<8;k++){d[k]=abs(q[k]*b-v[k]*a);if(!d[k]){cf=false;return true;}mn=min(mn,d[k]);}
 unsigned m=0;for(int k=0;k<8;k++){if(d[k]%mn)return false;int r=d[k]/mn;if(r>13)return false;m|=1u<<r;}
 return m==MU[0]||m==MU[1]||m==MU[2];}
void job(int i,int r,int j,int s){
 int q[8];for(int k=0;k<7;k++)q[k]=U[i][k];q[7]=U[i][r];
 int w[8];for(int k=0;k<7;k++)w[k]=U[j][k];w[7]=U[j][s];sort(w,w+8);
 long long t=0,dc=0,ps=0,pr=0,nt=0;
 do{for(int sg=0;sg<128;sg++){int v[8];v[0]=w[0];for(int k=1;k<8;k++)v[k]=(sg>>(k-1)&1)?-w[k]:w[k];t++;
   bool ok=true;for(int a=0;a<8&&ok;a++)for(int b=0;b<a;b++)if((q[a]==q[b]&&v[a]==v[b])||(q[a]==-q[b]&&v[a]==-v[b])){ok=false;break;}
   if(!ok)continue;dc++;
   for(int a=0;a<8&&ok;a++)for(int b=0;b<a&&ok;b++)for(int e:{-1,1}){bool cf;if(!lineok(q,v,a,b,e,cf)){ok=false;break;}}
   if(!ok)continue;ps++;
   bool P=false;for(int a=0;a<8;a++){int c=0;int ref=a?0:1;for(int k=0;k<8;k++)if(k!=a&&q[k]*v[ref]==v[k]*q[ref])c++;P|=c==7;}pr+=P;
   bool T=false;for(int a=0;a<8;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int x:{-1,1})for(int y:{-1,1})if(q[a]+x*q[b]+y*q[c]==0&&v[a]+x*v[b]+y*v[c]==0)T=true;
   if(!T||!P){lock_guard<mutex> g(mx);array<int,16> z;for(int k=0;k<8;k++)z[k]=q[k],z[k+8]=v[k];bad.insert(z);} if(!T)nt++;
 }}while(next_permutation(w,w+8));
 tot+=t;distinctc+=dc;pass+=ps;prod+=pr;noTriple+=nt;}
int main(){for(int i=0;i<3;i++)for(int x:U[i])MU[i]|=1u<<x;
 vector<array<int,4>> J;for(int i=0;i<3;i++)for(int r=0;r<7;r++)for(int j=0;j<3;j++)for(int s=0;s<7;s++)J.push_back({i,r,j,s});
 atomic<size_t> n{0};vector<thread> th;unsigned nt=max(1u,thread::hardware_concurrency());for(unsigned k=0;k<nt;k++)th.emplace_back([&]{size_t x;while((x=n++)<J.size())job(J[x][0],J[x][1],J[x][2],J[x][3]);});for(auto&t:th)t.join();
 printf("pairs=%lld distinct_rows=%lld pass=%lld product_type=%lld without_signed_triple=%lld nonproduct_or_tripleless=%zu\n",(long long)tot,(long long)distinctc,(long long)pass,(long long)prod,(long long)noTriple,bad.size());
 return tot==1137991680&&distinctc==1117670400&&pass==546&&prod==546&&noTriple==0&&bad.empty()?0:1;}
