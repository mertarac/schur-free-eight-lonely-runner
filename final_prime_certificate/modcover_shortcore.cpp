#include <bits/stdc++.h>
#include <omp.h>
using namespace std; using U=uint64_t;
#ifndef NW
#define NW 4
#endif
const int NMAX=NW*64;
struct B{
 U a[NW]{};
 bool any()const{for(auto x:a)if(x)return true;return false;}
 int cnt()const{int n=0;for(auto x:a)n+=__builtin_popcountll(x);return n;}
 bool has(int i)const{return (a[i>>6]>>(i&63))&1;}
 void set(int i){a[i>>6]|=U(1)<<(i&63);}
 void del(int i){a[i>>6]&=~(U(1)<<(i&63));}
 int first()const{for(int j=0;j<NW;j++)if(a[j])return 64*j+__builtin_ctzll(a[j]);return -1;}
};
B operator&(const B&x,const B&y){B z;for(int i=0;i<NW;i++)z.a[i]=x.a[i]&y.a[i];return z;}
B operator|(const B&x,const B&y){B z;for(int i=0;i<NW;i++)z.a[i]=x.a[i]|y.a[i];return z;}
B operator-(const B&x,const B&y){B z;for(int i=0;i<NW;i++)z.a[i]=x.a[i]&~y.a[i];return z;}
int p,n,inv[NMAX+1],rho[NMAX+1][NMAX+1];
B rows[NMAX],hits[NMAX],all;
B forb[NMAX][NMAX], compat[NMAX+1][NMAX];
atomic<bool> stopflag(false),timedout(false);
int timeout_s,maxweight;constexpr int MAXW=8;using Costs=array<B,MAXW+1>;
chrono::steady_clock::time_point start;
mutex out;
vector<int> witness;
int absres(int x){x%=p;if(x<0)x+=p;return min(x,p-x);}

// Exhaustive CRT lifts. Only corrected modular sign classes mod p are needed:
// independent negations do not affect grid coverage or relation counts.
constexpr int H=8;
using Small=array<int,H>; using Masks=array<U,4>;
bool unrestricted=false;int targetQ,heightB;atomic<unsigned long long> finalsurvive(0),shortvectors(0),checkedvectors(0);atomic<unsigned long long> finalnodes(0),finaleliminated(0);
array<Masks,6561> clause;
vector<vector<uint8_t>> liftcl[4]; // [layer][base speed mod (q/2)*p][odd time index]
int oddcount[4],powers3[8];
atomic<unsigned long long> reached(0),full(0),lift2(0),lift4(0),lift8(0);
void initlifts(){
 powers3[0]=1;for(int i=1;i<8;i++)powers3[i]=3*powers3[i-1];
 for(int k=0;k<6561;k++)for(int mask=0;mask<256;mask++){
  int h=k;bool ok=false;
  for(int i=0;i<8;i++,h/=3){int trit=h%3;if(trit&&((mask>>i)&1)==trit-1){ok=true;break;}}
  if(ok)clause[k][mask>>6]|=U(1)<<(mask&63);
 }
 for(int l=1;l<=3&&(1<<l)<=targetQ;l++){int N=(1<<l)*p,d=N/2;oddcount[l]=(d+1)/2;
  auto& a=liftcl[l];a.resize(d,vector<uint8_t>(oddcount[l]));
  for(int v=0;v<d;v++)for(int h=0;h<oddcount[l];h++){
   int t=2*h+1,z=(v*t)%N;
   if(8*min(z,N-z)<N)a[v][h]=1;else{z=(z+d)%N;if(8*min(z,N-z)<N)a[v][h]=2;}
  }
 }
}
void record(const Small& xs){lock_guard<mutex> g(out);if(!stopflag.load()){for(int x:xs)witness.push_back(x);stopflag.store(true);}}
bool has_lonely_time(const Small& v){
 // Good-time set is closed on the circle, not all of it (0 is bad). Every
 // nonempty component has a boundary point x=(8k+/-1)/(8v_i). It is enough
 // to test all lower interval ends (8k+1)/(8v_i); both signs used for clarity.
 int mx=*max_element(v.begin(),v.end());
 const int smallDen[]={8,9,10,11,12,13,14,15,16,17,19,23,24,29,31,32,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,251,509,1021};
 auto good=[&](int k,int den){for(int x:v){int y=int64_t(k)*x%den;if(8LL*min(y,den-y)<den)return false;}return true;};
 for(int den:smallDen)for(int k=1;k<=den/2;k++)if(good(k,den))return true;
 for(int x:v){int den=8*x;for(int k=1;k<=den/2;k+=8)if(good(k,den))return true;
  // Explicit second family up to 1/2 also covers all reflected endpoints.
  for(int k=7;k<=den/2;k+=8)if(good(k,den))return true;
 }
 return false;
}
bool actual_at_final(const Small& xs,int N){
 finalsurvive++;array<int,8> z{};int64_t B2=int64_t(heightB)*heightB;
 for(int d=1;d<=N/2;d++){int64_t norm=0;Small v{};
  for(int i=0;i<8;i++){z[i]+=xs[i];if(z[i]>=N)z[i]-=N;v[i]=min(z[i],N-z[i]);norm+=int64_t(v[i])*v[i];}
  if(norm>B2||!(d&1)||d%p==0)continue;shortvectors++;
  sort(v.begin(),v.end());if(v[0]<=0||adjacent_find(v.begin(),v.end())!=v.end())continue;
  int g=0;for(int x:v)g=gcd(g,x);if(g!=1)continue;
  bool schur=false;for(int i=0;i<8&&!schur;i++)for(int j=0;j<i;j++)if(binary_search(v.begin(),v.end(),v[i]+v[j])){schur=true;break;}
  if(schur)continue;checkedvectors++;if(!has_lonely_time(v)){record(v);return true;}
 }
 return false;
}
atomic<unsigned long long> freecalls(0),cachehits(0);
bool freetimeout(){if(stopflag.load())return true;if(timeout_s&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>timeout_s){timedout.store(true);stopflag.store(true);return true;}return false;}
atomic<unsigned long long> shortened(0),unaligned(0);
long long extended_inverse(int a,int m){long long x=a,y=m,s=1,t=0;while(y){long long q=x/y,z=x-q*y;x=y;y=z;z=s-q*t;s=t;t=z;}if(x!=1)return -1;return (s%m+m)%m;}
bool via_shortcore(const Small& x,int N,vector<int>& E){
 const int C=200;array<int,7> w{};int unit=1;
 auto fit=[&](int u){for(int i=0;i<7;i++){int v=int64_t(u)*x[i]%N;w[i]=min(v,N-v);if(w[i]>C)return false;}unit=u;return true;};
 bool found=fit(1);
 for(int j=0;j<7&&!found;j++)if(x[j]&1){
  auto inv=extended_inverse(x[j],N);if(inv<0)continue;
  for(int b=1;b<=C&&!found;b+=2){if(b%p==0)continue;found=fit(inv*b%N);}
 }
 if(!found){unaligned++;return false;}shortened++;
 vector<pair<int,int>> good={{1,N/2}},h;
 // Integral interval endpoints ceil((8k+1)N/(8w)), floor((8k+7)N/(8w)).
 for(int c:w){
  if(c==0)return false;
  vector<pair<int,int>> next;h.clear();
  for(int k=0;k<=c/2;k++){int lo=(int64_t(8*k+1)*N+8*c-1)/(8*c),hi=int64_t(8*k+7)*N/(8*c);
    lo=max(1,lo);hi=min(N/2,hi);if(lo<=hi)h.push_back({lo,hi});}
  size_t i=0,j=0;while(i<good.size()&&j<h.size()){
   int l=max(good[i].first,h[j].first),u=min(good[i].second,h[j].second);if(l<=u)next.push_back({l,u});
   if(good[i].second<=h[j].second)i++;else j++;
  }
  good.swap(next);if(good.empty())return true;
 }
 for(auto [l,h]:good)for(int t=l+!(l&1);t<=h&&!E.empty();t+=2){
   int orig=int64_t(unit)*t%N; // u scales the times equivalently to scaling all speeds.
   E.erase(remove_if(E.begin(),E.end(),[&](int v){int z=int64_t(orig)*v%N;return 8LL*min(z,N-z)>=N;}),E.end());
 }
 return true;
}
bool free_lifts(const Small& b,const vector<int>& old,int l){
 if(freetimeout())return false;freecalls++;
 int q=1<<l,N=q*p,d=N/2,H=(d+1)/2,anchor=0;while(anchor<7&&!(b[anchor]&1))anchor++;
 if(anchor==7)return false;
 array<vector<int>,128> domains;U alive[2]{};
 for(int m=0;m<128;m++){
 if((m>>anchor)&1)continue;bool noncanonical=false;
 for(int i=0;i<7&&!noncanonical;i++)if((m>>i)&1)for(int j=i+1;j<7;j++)if(b[i]==b[j]&& !((m>>j)&1)){noncanonical=true;break;}
 if(noncanonical)continue;
 Small x=b;for(int i=0;i<7;i++)x[i]+=d*((m>>i)&1);
 bool bad=false;
 if(q==targetQ){
  for(int i=0;i<7&&!bad;i++)for(int j=0;j<i&&!bad;j++){
   if(x[i]==x[j]||(x[i]+x[j])%N==0){bad=true;break;}
   for(int k=0;k<j&&!bad;k++)for(int u:{-1,1})for(int v:{-1,1})if((x[i]+u*x[j]+v*x[k])%N==0){bad=true;break;}}}
 if(bad)continue;
 auto& e=domains[m];e.reserve(2*old.size());
 for(int r:old)for(int y:{r,r+d}){
  bool forbidden=false;
  if(q==targetQ){for(int i=0;i<7&&!forbidden;i++){if(y==x[i]||(y+x[i])%N==0){forbidden=true;break;}
   for(int j=0;j<i&&!forbidden;j++)for(int u:{-1,1})for(int v:{-1,1})if((y+u*x[i]+v*x[j])%N==0){forbidden=true;break;}}}
  if(!forbidden)e.push_back(y);
 }
 if(!e.empty())alive[m>>6]|=U(1)<<(m&63);
 }
 int step=H*37/97+1;while(gcd(step,H)!=1)step++;int h=0;U exact[2]{};
 // Process all 128 orientation assignments together. When the 7 fixed speeds
 // miss an odd time, retain only the eighth residues which actually cover it.
 for(int nt=0;nt<H&&(alive[0]||alive[1]);nt++,h=(h+step)%H){
  if(nt==256 && H>=2048){
   for(int w=0;w<2;w++)for(U v=alive[w];v;v&=v-1){
    int m=64*w+__builtin_ctzll(v);Small x=b;for(int j=0;j<7;j++)x[j]+=d*((m>>j)&1);
    if(via_shortcore(x,N,domains[m])){U bit=U(1)<<(m&63);alive[w]&=~bit;if(!domains[m].empty())exact[w]|=bit;}
   }
   if(!(alive[0]||alive[1]))break;
  }
  int t=2*h+1,code=0;for(int i=0;i<7;i++){int z=int64_t(t)*b[i]%N;
   if(8*min(z,N-z)<N)code+=powers3[i];else{z=(z+d)%N;if(8*min(z,N-z)<N)code+=2*powers3[i];}}
  for(int w=0;w<2;w++)for(U miss=alive[w]&~clause[code][w];miss;miss&=miss-1){
   int m=64*w+__builtin_ctzll(miss);auto&e=domains[m];size_t k=0;
   for(int y:e){int z=int64_t(t)*y%N;if(8*min(z,N-z)<N)e[k++]=y;}e.resize(k);
   if(e.empty())alive[w]&=~(U(1)<<(m&63));
  }
 }
 alive[0]|=exact[0];alive[1]|=exact[1];
 for(int w=0;w<2;w++)for(U ok=alive[w];ok;ok&=ok-1){
  int m=64*w+__builtin_ctzll(ok);Small x=b;for(int i=0;i<7;i++)x[i]+=d*((m>>i)&1);
  if(q==targetQ){for(int e:domains[m]){x[7]=e;if(actual_at_final(x,N))return true;}}
  else if(free_lifts(x,domains[m],l+1))return true;
  if(freetimeout())return false;
 }
 return false;
}
bool lifts(const Small& base,int layer){
 if(stopflag.load())return false;if(timeout_s&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>timeout_s){timedout.store(true);stopflag.store(true);return false;}
 int q=1<<layer,N=q*p,d=N/2;
 if(layer==4){
  int own[8]={};for(int k=1;k<=d/2;k++){int s=-1;for(int i=0;i<8;i++){int z=int64_t(k)*base[i]%d;if(8*min(z,d-z)<d){if(s>=0){s=-2;break;}s=i;}}
   if(s>=0)++own[s];}
  int ix=min_element(own,own+8)-own;
  if(own[ix]<=8){Small b=base;swap(b[ix],b[7]);return free_lifts(b,vector<int>{b[7]},layer);}
 }
 Masks left;left.fill(~U(0));array<const uint8_t*,8> a{};
 // Only at a modulus exceeding sqrt(3)B. No true pair or triple relation can
 // persist modulo N for distinct positive Schur-free speeds of Euclidean norm <=B.
 // For y_i=base_i+d*bit_i, requiring c.y != 0 mod 2d for a relation c.base=0
 // mod d is the parity equation popcount(support(c)&mask) != (c.base/d) mod 2.
 if(q==targetQ){
  finalnodes++;vector<pair<int,int>> bad;
  auto rel=[&](int support,int s){if(s%d==0)bad.push_back({support,((s/d)%2+2)%2});};
  for(int i=0;i<8;i++)for(int j=0;j<i;j++){
   int ij=(1<<i)|(1<<j);rel(ij,base[i]-base[j]);rel(ij,base[i]+base[j]);
   for(int k=0;k<j;k++)for(int u:{-1,1})for(int v:{-1,1})
    rel(ij|(1<<k),base[i]+u*base[j]+v*base[k]);}
  U keep=0;for(int m=0;m<256;m++){for(auto [support,low]:bad)
   if(__builtin_parity(unsigned(support&m))==low){left[m>>6]&=~(U(1)<<(m&63));break;}}
  for(auto w:left)keep|=w;
  if(!keep){finaleliminated++;return false;}
 }
 int H=(d+1)/2;
 if(layer<=3)for(int i=0;i<8;i++)a[i]=liftcl[layer][base[i]].data();
 int step=H*37/97+1;while(gcd(step,H)!=1)++step;int h=0;
 for(int nt=0;nt<H;nt++,h=(h+step)%H){
  int code=0;if(layer<=3){for(int i=0;i<8;i++)code+=powers3[i]*a[i][h];}
  else{int t=2*h+1;for(int i=0;i<8;i++){int z=int64_t(t)*base[i]%N;
    if(8*min(z,N-z)<N)code+=powers3[i];
    else {z=(z+d)%N;if(8*min(z,N-z)<N)code+=2*powers3[i];}
  }}
  auto& ok=clause[code];U exist=0;
  for(int j=0;j<4;j++)exist|=(left[j]&=ok[j]);if(!exist)return false;
 }
 for(int w=0;w<4;w++)for(U z=left[w];z;z&=z-1){
  int m=w*64+__builtin_ctzll(z);
  if(layer>=2){int i=0;while(i<8&&!(base[i]&1))++i;if(i==8||((m>>i)&1))continue;}
  Small xs=base;int odd=0,div2=0,div4=0,div8=0;
  for(int i=0;i<8;i++){xs[i]+=d*((m>>i)&1);odd+=xs[i]%2;div2+=(xs[i]%2==0);div4+=(xs[i]%4==0);div8+=(xs[i]%8==0);}
  // A primitive counterexample has at least 2 odd speeds: if only one is odd,
  // take a 1/8-lonely time for the seven halved even speeds (known theorem),
  // divide this time by 2, and one of the two lifts is good for the odd speed.
  if(odd<2||!div2)continue;
  if(q>=4&&(!div4||odd+2*(div2-div4)<4))continue;
  if(q>=8&&(!div8||odd+(div2-div4)+2*(div4-div8)<4))continue;
  if(layer==1)lift2++;else if(layer==2)lift4++;else if(layer==3)lift8++;
  if(q==targetQ){if(actual_at_final(xs,N))return true;}else if(lifts(xs,layer+1))return true;
  if(stopflag.load())return false;
 }
 return false;
}
set<Small> canon_lists;mutex canon_mu;
Small canon(const Small& x){Small best{};best.fill(INT_MAX);for(int a:x){Small curr;for(int i=0;i<8;i++)curr[i]=absres(x[i]*inv[a]);sort(curr.begin(),curr.end());best=min(best,curr);}return best;}
bool complete(Small& xs,int k,int first,int left){
 if(stopflag.load())return false;
 if(timeout_s&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>timeout_s){timedout.store(true);stopflag.store(true);return false;}
 if(k==8){full++;Small v=canon(xs);{lock_guard<mutex> g(canon_mu);if(!canon_lists.insert(v).second){cachehits++;return false;}}return lifts(v,1);}
 for(int x=first;x<=n;x++){
  int c=0;if(!unrestricted)for(int i=0;i<k;i++)for(int j=0;j<i;j++){
   if(absres(xs[i]+xs[j])==x||absres(xs[i]-xs[j])==x)c++;
  }
  if(c>left)continue;xs[k]=x;if(complete(xs,k+1,x,left-c))return true;
  if(stopflag.load())return false;
 }
 return false;
}
bool checkp(B ch,int left){
 reached++;Small xs{};int k=0;
 for(int x;(x=ch.first())>=0;){ch.del(x);xs[k++]=x+1;}
 return complete(xs,k,1,left);
}
B valid(const Costs& c,int left){B av;for(int j=0;j<=left;j++)av=av|c[j];return av;}
void inc(Costs& c,B mask,int left){for(int j=left;j>0;--j)c[j]=(c[j]-mask)|(c[j-1]&mask);c[0]=c[0]-mask;}
B restrict_after(B av,Costs& c,B ch,int x,int minrho,int left){if(!unrestricted)for(int y;(y=ch.first())>=0;){ch.del(y);inc(c,forb[x][y],left);}return av&compat[minrho][x]&valid(c,left);}
int weight(const Costs& c,int x,int left){for(int j=0;j<=left;j++)if(c[j].has(x))return j;return left+1;}
bool dfs(B av,Costs costs,B ch,B act,int rem,int minrho,int left,U& nodes){
 ++nodes;if((nodes&0x3ffff)==0){if(stopflag.load())return false;if(timeout_s&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>timeout_s){timedout.store(true);stopflag.store(true);return false;}}
 if(!act.any())return checkp(ch,left); if(rem==0||!av.any()) return false;
 if(rem==1){for(int i;(i=act.first())>=0;){act.del(i);av=av&rows[i];if(!av.any())return false;}for(int x;(x=av.first())>=0;){av.del(x);B more=ch;more.set(x);int toll=weight(costs,x,left);if(toll<=left&&checkp(more,left-toll))return true;if(stopflag.load())return false;}return false;}
 // pivot on time with fewest remaining candidate speeds; disjoint packing bound
 B pivot,used; int best=n+1,lb=0;
 for(B t=act;t.any();){int i=t.first();t.del(i);
 B opts=av&rows[i];int c=opts.cnt();if(!c)return false;if(c<best){best=c;pivot=opts;}if(!(used&opts).any()){used=used|opts;if(++lb>rem)return false;}if(best==1)break;
 }
 // A solution can also branch on a speed covering at least 1/rem of the remaining times.
 int outstanding=act.cnt();int thresh=(outstanding+rem-1)/rem,top[8]={};
 B high;
 if(best>1){
   for(B a=av;a.any();){int x=a.first();a.del(x);int c=(act&hits[x]).cnt();
    if(c>=thresh)high.set(x);
    if(c>top[rem-1]){int i=rem-1;while(i>0&&c>top[i-1]){top[i]=top[i-1];--i;}top[i]=c;}
   }
   if(accumulate(top,top+rem,0)<outstanding)return false;
   if(high.cnt()<best)pivot=high;
 }
 for(int x;(x=pivot.first())>=0;){pivot.del(x);av.del(x);int cost=weight(costs,x,left);if(cost>left)continue;B c=ch;c.set(x);Costs next=costs;B nextav=restrict_after(av,next,ch,x,minrho,left-cost);if(dfs(nextav,next,c,act-hits[x],rem-1,minrho,left-cost,nodes))return true;if(stopflag.load())return false;}
 return false;
}
int main(int argc,char**argv){
 p=atoi(argv[1]);timeout_s=argc>2?atoi(argv[2]):30;n=(p-1)/2;int slots=argc>3?atoi(argv[3]):8;maxweight=argc>4?atoi(argv[4]):0;if(maxweight>MAXW)return 3;if(maxweight<0){unrestricted=true;maxweight=0;}if(n>NMAX||slots!=8)return 2;heightB=argc>5?atoi(argv[5]):151936;if(heightB<1)return 4;targetQ=2;while(int64_t(targetQ)*p<=2LL*heightB){targetQ*=2;if(targetQ>262144)return 4;}initlifts();
 for(int i=1;i<=n;i++)for(int j=1;j<p;j++)if(i*j%p==1){inv[i]=j;break;}
 for(int i=1;i<=n;i++){all.set(i-1);for(int j=1;j<=n;j++){if(8*absres(i*j)<p){rows[i-1].set(j-1);hits[j-1].set(i-1);}rho[i][j]=min(absres(i*inv[j]),absres(j*inv[i]));if(i!=j){int s=absres(i+j),d=absres(i-j);if(s)forb[i-1][j-1].set(s-1);if(d)forb[i-1][j-1].set(d-1);}}}
 // Cover singleton impossible except tiny primes; all p>=11 considered.
 vector<int> rs;for(int r=2;r<=n;r++)if(rho[1][r]==r)rs.push_back(r);
 for(int r:rs)for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)if(rho[i][j]>=r)compat[r][i-1].set(j-1);
 start=chrono::steady_clock::now();U total=0;int finished=0;
 #pragma omp parallel for reduction(+:total,finished) schedule(dynamic,1)
 for(int t=0;t<(int)rs.size();t++){
   if(stopflag.load())continue;int r=rs[t];B av=all,ch,act;ch.set(0);ch.set(r-1);av=av-ch;Costs costs{};costs[0]=all;if(!unrestricted)inc(costs,forb[0][r-1],maxweight);av=av&compat[r][0]&compat[r][r-1]&valid(costs,maxweight);act=all-(hits[0]|hits[r-1]);
   U nodes=0;bool result=dfs(av,costs,ch,act,slots-2,r,maxweight,nodes);total+=nodes;if(!stopflag.load())finished++;
 }
 double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 cout<<p<<" weight<="<<(unrestricted?56:maxweight)<<" "<<(timedout.load()?"TIMEOUT":witness.empty()?"UNSAT":"COVER")<<" nodes="<<total<<" branches="<<finished<<"/"<<rs.size()<<" time="<<sec<<" shortcore="<<shortened<<" not_short="<<unaligned<<" freecalls="<<freecalls<<" cachehits="<<cachehits<<" unrestricted="<<unrestricted<<" finalsurvive="<<finalsurvive<<" shortvectors="<<shortvectors<<" actual_evaluated="<<checkedvectors<<" heightB="<<heightB<<" final_mod="<<targetQ*p<<" final_nodes="<<finalnodes<<" final_parity_eliminated="<<finaleliminated<<" liftq="<<targetQ<<" pcover_nodes="<<reached<<" full_lists="<<full<<" passing_assignments_2_4_8="<<lift2<<","<<lift4<<","<<lift8<<" witness";for(int x:witness)cout<<" "<<x;cout<<endl;
}
