#define main grid_app_main
#include "reanchor.cpp"
#undef main
#include <random>
int main(){std::mt19937 rng(91281);int tests=0;
 for(int p:{11,13,17,23,37})for(int q:{2,4,8,16,32,64})for(int test=0;test<50;test++){
  int m=p*q,n=2*m;A7 a;a[0]=1;for(int j=1;j<7;j++){do a[j]=rng()%m;while(!a[j]||a[j]%p==0);}
  int w=rng()%64;vector<int> expected,actual;for(int r=1;r<n;r+=max(1,n/200))actual.push_back(r);
  for(int r:actual){bool ok=true;for(int k=1;k<=m;k+=2){
   bool hit=active(k,r,n);for(int j=0;j<7;j++){int x=a[j];if(j&&(w>>(j-1)&1))x+=m;hit|=active(k,x,n);}if(!hit){ok=false;break;}
   }if(ok)expected.push_back(r);}
  sparse_complement(a,w,actual,m);if(actual!=expected){cerr<<"failed "<<p<<" "<<q<<" "<<w<<endl;return 1;}tests++;
 }
 cout<<tests<<" independently compared interval complements OK"<<endl;
}
