#include <algorithm>
#include <array>
#include <bitset>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t; using A8=array<int,8>; using A7=array<int,7>; using B=bitset<160>;
int P,H,Q,lim,T; bool colored=true;
vector<B> bad,passer;
map<A7,set<int>> input;
set<A8> lists;
uint64_t searchnodes=0,liftnodes=0,leaves=0,checks=0,finalcalls=0;int maxdomain=0;
bool quit=false,found=false;chrono::steady_clock::time_point st;
int center(int64_t k,int m){int r=k%m;return min(r,m-r);}
bool active(int t,int v,int m){return 8*center((int64_t)t*v,m)<m;}
bool expired(){if(T&&chrono::duration<double>(chrono::steady_clock::now()-st).count()>T)quit=true;return quit;}
void add(A8 xs){
 sort(xs.begin(),xs.end());if(!lists.insert(xs).second)return;
 // smallest class is the designated anchor 1. Choose an eighth coordinate so
 // that fixed seven classes leave as few private grid points as possible.
 int own[8]={};for(int k=1;k<=H;k++){int n=0,pi=0;for(int i=0;i<8;i++)if(bad[xs[i]][k]){n++;pi=i;}if(n==1)own[pi]++;}
 int fi=1;for(int i=2;i<8;i++)if(own[i]<=own[fi])fi=i;
 A7 key{};int t=0;for(int i=0;i<8;i++)if(i!=fi)key[t++]=xs[i];input[key].insert(xs[fi]);
}
void fill_list(A8 &x,int d,int lo){
 if(d==8){add(x);return;}for(int y=lo;y<=H;y++){x[d]=y;fill_list(x,d+1,y);}
}
void pc(B uncovered,B allowed,A8& xs,int d){
 if((++searchnodes%65536)==0&&expired())return;
 if(uncovered.none()){fill_list(xs,d,1);return;}if(d==8)return;
 B options;int best=200;
 for(int k=1;k<=H;k++)if(uncovered[k]){
  B a=allowed&passer[k];int z=a.count();if(!z)return;if(z<best){best=z;options=a;}
  if(best==1)break;
 }
 if(d==7){
  for(int k=1;k<=H;k++)if(uncovered[k])options &=passer[k];
  for(int i=1;i<=H;i++)if(options[i]){xs[d]=i;add(xs);}return;
 }
 // Keep each larger sibling eligible; exclude earlier siblings. Any completion
 // has a unique first eligible class in this pivot's ordered alternatives.
 for(int i=1;i<=H;i++)if(options[i]){allowed.reset(i);xs[d]=i;pc(uncovered&~bad[i],allowed,xs,d+1);if(quit)return;}
}
bool admissible(const A8& x){
 int g=0;int64_t s=0;for(int i=0;i<8;i++){if(!x[i]||(i&&x[i-1]==x[i]))return false;s+=(int64_t)x[i]*x[i];g=gcd(g,x[i]);}
 if(g!=1||s>(int64_t)lim*lim)return false;
 for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(binary_search(x.begin(),x.end(),x[i]+x[j]))return false;
 return true;
}
bool endpoint_good(const A8& x){
 auto ok=[&](int t,int m){for(int v:x)if(active(t,v,m))return false;return true;};
 for(int m=2;m<128;m++)for(int t=1;t<=m/2;t++)if(ok(t,m))return true;
 for(int v:x){int m=8*v;for(int t=1;t<=m/2;t+=8)if(ok(t,m))return true;for(int t=7;t<=m/2;t+=8)if(ok(t,m))return true;}
 return false;
}
void leaf(A8 x,int n){
 leaves++;
 for(int i=0;i<8;i++)for(int j=0;j<i;j++){
  if(x[i]==x[j]||(x[i]+x[j])%n==0)return;
  for(int k=0;k<j;k++)for(int u:{-1,1})for(int v:{-1,1})if((x[i]+u*x[j]+v*x[k])%n==0)return;
 }
 finalcalls++;for(int d=1;d<n/2;d+=2)if(d%P){
  A8 actual;for(int i=0;i<8;i++)actual[i]=center((int64_t)d*x[i],n);sort(actual.begin(),actual.end());if(!admissible(actual))continue;
  checks++;if(!endpoint_good(actual)){found=quit=true;for(int a:actual)cerr<<a<<" ";cerr<<endl;return;}
 }
}
U ones[6]{};

// Exact alternative for nearly covering seven-small-coordinate projections.
int64_t fld(int64_t x,int d){return x/d-(x<0&&x%d!=0);}
bool sparse_complement(const A7& base,int w,vector<int>&free,int m){
 int n=2*m,K=(m+1)/2;vector<pair<int,int>> all;
 for(int i=0;i<7;i++){
  int v=base[i]+((i&&((w>>(i-1))&1))?m:0);int c=v%m;if(c>m/2)c-=m;int j=((v-c)/m)&1;c=abs(c);if(c==0)abort();
  for(int l=0;l<=c/2+2;l++){
   int64_t u=int64_t(8*l-4*j-1)*n;int64_t tlo=max<int64_t>(1,fld(u,8*c)+1),thi=min<int64_t>(m,-fld(-(u+2LL*n),8*c)-1);
   if(tlo>thi)continue;int aa=tlo/2,bb=(thi-1)/2;
   if(aa<=bb)all.emplace_back(aa,bb);
  }
 }
 sort(all.begin(),all.end());int last=0;
 auto gap=[&](int end){for(;last<end&&!free.empty();last++){int k=0,t=2*last+1;for(int e:free)if(active(t,e,n))free[k++]=e;free.resize(k);}return !free.empty();};
 for(auto [a,b]:all){if(a>last&&!gap(a))return false;last=max(last,b+1);}
 return gap(K);
}

map<A7,set<int>> stage;set<A8> reduced8;long long reoriented=0;
void reorient(A8 a,int n){
 // Normalize only at 8p; exact equality mod n, coordinate signs/permutations
 // and multiplication by a unit preserve every needed future lift orbit.
 for(int&i:a)i=center(i,n);sort(a.begin(),a.end());
 if(!reduced8.insert(a).second)return;
 int own[8]{};for(int k=1;k<=n/2;k++){int single=-1;
  for(int i=0;i<8;i++)if(active(k,a[i],n)){if(single>=0){single=-2;break;}single=i;}if(single>=0)own[single]++;}
 int m=*min_element(own,own+8);A8 best;best.fill(INT32_MAX);
 for(int f=0;f<8;f++)if(own[f]==m)for(int j=0;j<8;j++)if(j!=f&&gcd(a[j],n)==1){
  int u=1;while((u*a[j])%n!=1)++u;A8 b{};b[0]=1;b[7]=center((int64_t)u*a[f],n);int z=1;
  for(int i=0;i<8;i++)if(i!=f&&i!=j)b[z++]=center((int64_t)u*a[i],n);
  sort(b.begin()+1,b.begin()+7);best=min(best,b);
 }
 if(best[0]!=1)abort();A7 fixed;copy_n(best.begin(),7,fixed.begin());stage[fixed].insert(best[7]);reoriented++;
}
void extend(const A7& x,const vector<int>&old,int m){
 if(expired())return;liftnodes++;int n=m*2;
 // x[0] = 1 exactly at all levels. Decisions for other six fixed slots are
 // bits of w. Keep free domain separately for each of the 64 decisions.
 array<vector<int>,64> pool;U survivors=0;for(int w=0;w<64;w++){
  bool dup=false;for(int i=1;i<6;i++)if(w>>(i-1)&1)for(int j=i+1;j<7;j++)
    if(x[i]==x[j]&&!(w>>(j-1)&1))dup=true;
  if(dup)continue;
  A7 y=x;for(int i=1;i<7;i++)if(w>>(i-1)&1)y[i]+=m;
  int odd=0;bool z8=false;for(int i:y){odd+=i&1;z8|=!(i%8);}
  const bool late=int64_t(n)*n>3LL*lim*lim;
  if(late){bool invalid=false;for(int i=0;i<7&&!invalid;i++)for(int j=0;j<i&&!invalid;j++){
   if(y[i]==y[j]||(y[i]+y[j])%n==0){invalid=true;break;}
   for(int t=0;t<j&&!invalid;t++)for(int e:{-1,1})for(int f:{-1,1})if((y[i]+e*y[j]+f*y[t])%n==0){invalid=true;break;}
  }if(invalid)continue;}

  for(int f:old)for(int e:{f,f+m}){
    
    if(late){bool invalid=false;for(int i=0;i<7&&!invalid;i++){
      if(y[i]==e||(y[i]+e)%n==0){invalid=true;break;}
      for(int j=0;j<i&&!invalid;j++)for(int u:{-1,1})for(int v:{-1,1})
        if((e+u*y[i]+v*y[j])%n==0){invalid=true;break;}}
      if(invalid)continue;}
if(n%2==0&&odd+(e&1)<2)continue;
    if(n%8==0&&!z8&&e%8!=0)continue;
    pool[w].push_back(e);
  }
  if(pool[w].size())survivors|=U(1)<<w;
 }
 maxdomain=max(maxdomain,(int)old.size());
 int K=(m+1)/2,step=K*2/5+1;while(gcd(step,K)!=1)step++;int h=K/2;
 int csum=0;for(int i:x)csum+=center(i,m);
 for(int z=0;z<K&&survivors;z++,h=(h+step)%K){
  if(z==96 && (int64_t)csum*40<n){
   for(U u=survivors;u;u&=u-1){int w=__builtin_ctzll(u);if(!sparse_complement(x,w,pool[w],m))survivors^=U(1)<<w;}
   break;
  }
  int t=2*h+1;
  if(active(t,1,n))continue;U miss=survivors;
  for(int i=1;i<7&&miss;i++){
    int s=int64_t(t)*x[i]%n;
    if(8*min(s,n-s)<n)miss &=ones[i-1]; // low lift hits, misses only if raised
    else {s=(s+m)%n;if(8*min(s,n-s)<n)miss &=~ones[i-1];}
  }
  while(miss){int w=__builtin_ctzll(miss);miss &=miss-1;auto &d=pool[w];int k=0;
   for(int e:d)if(active(t,e,n))d[k++]=e;d.resize(k);if(!k)survivors ^=U(1)<<w;
  }
 }
 while(survivors){int w=__builtin_ctzll(survivors);survivors &=survivors-1;
  A7 y=x;for(int i=1;i<7;i++)if(w>>(i-1)&1)y[i]+=m;
  if(n==8*P&&n<Q){for(int f:pool[w]){A8 a;copy(y.begin(),y.end(),a.begin());a[7]=f;reorient(a,n);}}
  else if(n==Q){for(int f:pool[w]){A8 a;copy(y.begin(),y.end(),a.begin());a[7]=f;leaf(a,n);if(quit)return;}}
  else extend(y,pool[w],n);
  if(quit)return;
 }
}
int main(int argc,char**args){
 if(argc<3)return 2;P=atoi(args[1]);lim=atoi(args[2]);T=argc>3?atoi(args[3]):0;H=P/2;if(H>=159||P<11)return 2;
 for(int d=2;d*d<=P;d++)if(P%d==0)return 2;
 Q=P;while(Q<=2*lim)Q*=2;st=chrono::steady_clock::now();
 bad.resize(H+1);passer.resize(H+1);B unc,av;for(int k=1;k<=H;k++){unc.set(k);if(k>1)av.set(k);for(int a=1;a<=H;a++)if(active(k,a,P)){bad[a].set(k);passer[k].set(a);}}
 A8 xs;xs[0]=1;pc(unc&~bad[1],av,xs,1);
 for(int i=0;i<6;i++)for(int w=0;w<64;w++)if(w>>i&1)ones[i]|=U(1)<<w;
 size_t done=0;
 for(auto&kv:input){vector<int> fr(kv.second.begin(),kv.second.end());extend(kv.first,fr,P);if(quit)break;done++;}
 size_t done2=0;
 for(auto&kv:stage){if(quit)break;vector<int> fr(kv.second.begin(),kv.second.end());extend(kv.first,fr,8*P);if(quit)break;done2++;}
 cout<<P<<" "<<(found?"COUNTEREXAMPLE":quit?"TIMEOUT":"CLEAR")<<" B="<<lim<<" modulus="<<Q<<" nodes="<<searchnodes<<" base_multisets="<<lists.size()<<" families="<<done<<"/"<<input.size()<<" packets8="<<done2<<"/"<<stage.size()<<" rows8="<<reoriented<<" dyadic_nodes="<<liftnodes<<" leaf="<<leaves<<" leaf_orbits="<<finalcalls<<" actual="<<checks<<" maxfree="<<maxdomain<<" seconds="<<chrono::duration<double>(chrono::steady_clock::now()-st).count()<<endl;
}
