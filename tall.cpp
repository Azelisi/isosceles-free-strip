// column 0: rows r0-h_i; columns x>=1: one point in row r0-2i for c_i<=x<c_{i+1}. Checks all isosceles triangles.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int main(int c,char**v){double mul=atof(v[1]);int shift=atoi(v[2]);vector<ll>h{0};for(int i=3;i<c;i++)h.push_back(atoll(v[i]));int f=h.size()-1;
 vector<ll>C(f+2);C[0]=1;for(int i=1;i<=f;i++)C[i]=((h[i]-2*i+2)*(h[i]-2*i+2)-4LL*(f-i+1)*(f-i+1)-1)/2+shift;
 ll n=(ll)(mul*h[f]*h[f]);vector<pair<ll,ll>>P;for(int i=1;i<=f;i++)P.push_back({0,-h[i]});int i=0;for(ll x=1;x<n;x++){while(i<f&&x>=C[i+1])i++;P.push_back({x,-2*i});}
 ll bad=0;vector<pair<ll,int>>D(P.size());int shown=0;
 for(size_t a=0;a<P.size();a++){for(size_t b=0;b<P.size();b++){ll dx=P[b].first-P[a].first,dy=P[b].second-P[a].second;D[b]={dx*dx+dy*dy,(int)b};}sort(D.begin(),D.end());
  for(size_t s=1;s<D.size();){size_t e=s;while(e<D.size()&&D[e].first==D[s].first)e++;for(size_t p=s;p<e;p++)for(size_t q=p+1;q<e;q++){auto&A=P[a];auto&B=P[D[p].second];auto&E=P[D[q].second];ll cr=(B.first-A.first)*(E.second-A.second)-(B.second-A.second)*(E.first-A.first);if(cr){bad++;if(shown++<4)printf("  tri apex(%lld,%lld) (%lld,%lld) (%lld,%lld)\n",A.first,A.second,B.first,B.second,E.first,E.second);}}s=e;}}
 printf("f=%d k=%lld columns=%lld points=%zu excess=%lld bad=%lld steps:",f,h[f]+1,n,P.size(),(ll)P.size()-n,bad);for(int j=1;j<=f;j++)printf(" %lld",C[j]);puts("");}
