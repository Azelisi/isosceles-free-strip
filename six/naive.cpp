// Independent check: every new point is tested against all pairs of earlier points, no stored forbidden cells.
// naive heads C0 | naive local r lo hi
#include <iostream>
#include <vector>
#include <map>
#include <string>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
struct P{int x,y;}; static std::vector<P> S; static std::vector<int> W; static long long nodes; static int top=-99,deep; static uint64_t sum;
static std::map<std::string,long long> C; static bool loc; static int c0,lo,hi,R;
static const int G[]={0,5,4,5,4,4,4,4,4,3,4,5,5,4,4,3,4,5,4,3,4,3,3,3,4,3,4,3,3,3,3,3,3,3,4};
static long sq(P a,P b){ return long(a.x-b.x)*(a.x-b.x)+long(a.y-b.y)*(a.y-b.y); }
static bool good(P c){ for(size_t i=S.size();i-->0;){ long ac=sq(S[i],c); for(size_t j=i;j-->0;){ long bc=sq(S[j],c),ab=sq(S[i],S[j]); if(ac!=bc&&ac!=ab&&bc!=ab) continue; if((S[i].x-c.x)*(S[j].y-c.y)!=(S[j].x-c.x)*(S[i].y-c.y)) return false; } } return true; }
static void rec(int e); 
static void column(int y,int mask,int e){ // choose the points of the next column row by row
  if(y==6){ e-=1; int n=W.size()+1; if(loc?(e<lo||e>hi):(e<1||e>(n<35?G[n]:3))) return; W.push_back(mask); top=std::max(top,e); deep=std::max(deep,n);
    bool one=mask&&!(mask&(mask-1)); int k=0; while(one&&k<n&&W[n-1-k]==mask) k++; 
    if(k>=6&&(loc||n>=c0)){ uint64_t h=1469598103934665603ull; for(int m:W) h=(h^(m+1))*1099511628211ull; sum+=h; int r=0; while(!(mask>>r&1)) r++; C[(loc?"to "+std::to_string(r)+" delta ":"P=")+std::to_string(e)]++; } else rec(e); W.pop_back(); return; }
  column(y+1,mask,e); P c{(int)W.size(),y}; if(good(c)){ S.push_back(c); column(y+1,mask|1<<y,e+1); S.pop_back(); } }
static void rec(int e){ nodes++; column(0,0,e); }
int main(int a,char**v){ loc=std::string(v[1])=="local"; if(loc){ R=atoi(v[2]); lo=atoi(v[3]); hi=atoi(v[4]); for(int i=0;i<6;i++){ S.push_back({i,R}); W.push_back(1<<R); } } else c0=atoi(v[2]); rec(0);
  for(auto&p:C) std::cout<<(loc?"from "+std::to_string(R)+" ":"")<<p.first<<": "<<p.second<<"\n"; std::cout<<"nodes="<<nodes<<" longest="<<deep<<" highest="<<top<<" checksum="<<sum<<std::endl; }
