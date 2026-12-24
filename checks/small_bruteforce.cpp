// Brute force: prints every primitive 8-subset of [1,N] with ML < 1/8.
//
// The set of good times is closed and omits t = 0, so if it is nonempty it has a
// boundary point t = j/(8v) with v a speed and j = +-1 mod 8. Testing those times
// is therefore exact. All arithmetic is in integers. Shares no code with the solvers.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <functional>
#include <numeric>
#include <set>
#include <vector>
using namespace std; typedef long long ll; const int W=128;struct BS{unsigned long long w[W]={};void set(int i){w[i>>6]|=1ull<<(i&63);}bool operator[](int i)const{return w[i>>6]>>(i&63)&1;}
bool none()const{for(int i=0;i<W;i++)if(w[i])return false;return true;}BS operator&(const BS&o)const{BS r;for(int i=0;i<W;i++)r.w[i]=w[i]&o.w[i];return r;}
size_t next(size_t i)const{for(size_t k=i>>6;k<W;k++){unsigned long long x=w[k];if(k==(i>>6))x&=~0ull<<(i&63);if(x)return k*64+__builtin_ctzll(x);}return 1<<30;}
size_t _Find_first()const{return next(0);}size_t _Find_next(size_t i)const{return i+1>=W*64?1<<30:next(i+1);}};
int N; vector<pair<int,int>> T; vector<BS> goodb; int c[8]; vector<array<int,8>> out;
int main(int a,char**v){N=atoi(v[1]);set<pair<int,int>> s;
 for(int x=1;x<=N;x++)for(int j=1;2*j<=8*x;j++)if(j%8==1||j%8==7){int g=std::gcd(j,8*x);s.insert({j/g,8*x/g});}
 T.assign(s.begin(),s.end());if(T.size()>8192){puts("big");return 1;}
 goodb.resize(N+1);for(int x=1;x<=N;x++)for(size_t i=0;i<T.size();i++){ll r=(ll)x*T[i].first%T[i].second;r=min(r,T[i].second-r);if(8*r>=T[i].second)goodb[x].set(i);}
 // hitting-set DFS: pick a time still good for all chosen, branch on speeds bad there
 set<array<int,8>> res;
 function<void(vector<int>&,BS,BS)> rec=[&](vector<int>&cur,BS live,BS banned){
  if(live.none()){ // fill arbitrarily
   vector<int> rest;for(int x=1;x<=N;x++)if(!count(cur.begin(),cur.end(),x))rest.push_back(x);
   int need=8-cur.size();vector<int> pick;
   function<void(int)> f=[&](int i){if((int)pick.size()==need){array<int,8> z;int k=0,g=0;for(int x:cur)z[k++]=x;for(int x:pick)z[k++]=x;for(int x:z)g=std::gcd(g,x);if(g==1){sort(z.begin(),z.end());res.insert(z);}return;}
    for(;i<(int)rest.size();i++){pick.push_back(rest[i]);f(i+1);pick.pop_back();}};f(0);return;}
  if(cur.size()==8)return;
  int bi=-1,bc=999;int step=0;for(size_t i=live._Find_first();i<T.size();i=live._Find_next(i)){int k=0;for(int x=1;x<=N;x++)if(!goodb[x][i]&&!banned[x])k++;if(k<bc){bc=k;bi=i;}if(!k)return;if(++step>60)break;}
  BS b=banned;for(int x=1;x<=N;x++)if(!goodb[x][bi]&&!banned[x]){b.set(x);cur.push_back(x);rec(cur,live&goodb[x],b);cur.pop_back();}
 };
 vector<int> cur;BS live;for(size_t i=0;i<T.size();i++)live.set(i);rec(cur,live,BS());
 int schurfree=0;for(auto&z:res){bool f=true;for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(binary_search(z.begin(),z.end(),z[i]+z[j]))f=false;schurfree+=f;for(int x:z)printf("%d ",x);puts("");}
 fprintf(stderr,"N=%d total=%zu schurfree=%d\n",N,res.size(),schurfree);}
