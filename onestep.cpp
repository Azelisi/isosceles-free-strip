#include <cstdio>
#include <vector>
#include <algorithm>
#include <cmath>
#include <cstdlib>
using namespace std; typedef long long ll; typedef pair<int,int> P;
bool prime(int n){ if(n<2) return false; for(int i=2;i*i<=n;i++) if(n%i==0) return false; return true; }
ll bad(const vector<P>&S,bool show){ ll b=0; int m=S.size(); vector<pair<ll,int>> d(m);
  for(int a=0;a<m;a++){ for(int i=0;i<m;i++){ ll x=S[i].first-S[a].first,y=S[i].second-S[a].second; d[i]={x*x+y*y,i}; }
    sort(d.begin(),d.end());
    for(int i=0;i<m;i++) for(int j=i+1;j<m&&d[j].first==d[i].first;j++){ P A=S[a],B=S[d[i].second],C=S[d[j].second];
      ll cr=(ll)(B.first-A.first)*(C.second-A.second)-(ll)(C.first-A.first)*(B.second-A.second);
      if(cr){ if(show&&b<3) printf("   apex(%d,%d) (%d,%d) (%d,%d)\n",A.first,A.second,B.first,B.second,C.first,C.second); b++; } } } return b; }
int main(int c,char**v){
  for(int N: {13,17,23,31,43,53,71}){
    // one end: rows 0..N, run in row 0 for x<c0, then row 1
    vector<int> p; for(int q=3;q<=N;q++) if(prime(q)&&2*q*q>N*N) p.push_back(q);
    if(p.empty()) continue; int hi=p.back(), lo=p[0];
    for(int c0: {hi*hi/2+1, lo*lo}){
      int n=3*hi*hi/2+50; vector<P> S; for(int q:p) S.push_back({0,q}); for(int x=1;x<n;x++) S.push_back({x,x<c0?0:1});
      printf("one end: k=%d f=%zu c=%d n=%d excess=%d bad=%lld\n",hi+1,p.size(),c0,n,(int)S.size()-n,bad(S,true)); }
  }
  for(int N: {23,31,43,53,61}){
    // two ends: left rows 0->1, right 2->1; left heights prime in (N/sqrt2,N], right heights q, q-2 prime, below all left heights
    vector<int> p,q; for(int a=3;a<=N;a++) if(prime(a)&&2*a*a>N*N) p.push_back(a);
    int M=p[0]-3; while(M>3&&!prime(M)) M--; for(int a=3;a<=M;a++) if(prime(a)&&2*a*a>M*M) q.push_back(a+2);
    int cl=p.back()*p.back()/2+1, cr=M*M/2+1;
    for(int par=0;par<2;par++){ int n=2*(cl+cr)+N*N/2+par; vector<P> S; for(int a:p) S.push_back({0,a}); for(int a:q) S.push_back({n-1,a});
      for(int x=1;x<n-1;x++) S.push_back({x, x<cl?0:(n-1-x<cr?2:1)});
      printf("two ends: k=%d f=%zu+%zu n=%d excess=%d bad=%lld\n",p.back()+1,p.size(),q.size(),n,(int)S.size()-n,bad(S,true)); }
  }
}
