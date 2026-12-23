// Six rows. Words of columns (masks), exact isosceles test, forbidden cells kept for all later columns.
// heads L CAP      : all prefixes with 1<=P(c)<=g(c) up to the first column c>=C0 where the last L columns are one equal single point
// local L CAP lo hi: start with L columns r, all continuations with lo<=delta<=hi up to the next clean column
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <map>
#include <cmath>
#include <string>
using namespace std; typedef long long ll; typedef unsigned char u8;
int K=6,L=4,CAP=80,C0=35,W; int gt[40]={0,5,4,5,4,4,4,4,4,3,4,5,5,4,4,3,4,5,4,3,4,3,3,3,4,3,4,3,3,3,3,3,3,3,4};
int g(int c){ return c<35?gt[c]:3; }
struct F{ u8 f[400]; u8 all; u8 used; }; // f[x]: closed rows of column x; all: rows closed for every later column; used: rows with a point
F fr[400]; int w[400]; int sqt[200000]; ll nodes; int maxd; map<string,ll> cnt; FILE*out; bool local; int lo=1,hi=3,keep=-99;
int isq(ll r){ if(r<0) return -1; if(r<200000) return sqt[r]; ll z=llround(sqrt((double)r)); return z*z==r?z:-1; }
bool iso(int ax,int ay,int bx,int by,int cx,int cy){ ll cr=(ll)(bx-ax)*(cy-ay)-(ll)(by-ay)*(cx-ax); if(!cr) return false; ll p=(ll)(ax-bx)*(ax-bx)+(ay-by)*(ay-by),q=(ll)(cx-bx)*(cx-bx)+(cy-by)*(cy-by),r=(ll)(ax-cx)*(ax-cx)+(ay-cy)*(ay-cy); return p==q||q==r||p==r; }
bool place(int x,int m){ // column x gets mask m; false if a triangle appears
  F&o=fr[x]; if(m&(o.f[x]|o.all)) return false;
  for(int a=0;a<K;a++) if(m>>a&1) for(int b=a+1;b<K;b++) if(m>>b&1){ if(!((a+b)&1)&&(o.used>>((a+b)/2)&1)) return false;
    for(int c=max(0,x-K);c<x;c++) for(int y=0;y<K;y++) if(w[c]>>y&1) if(iso(c,y,x,a,x,b)) return false; }
  F&n=fr[x+1]; n.all=o.all; n.used=o.used|m; memcpy(n.f+x+1,o.f+x+1,W-x-1); w[x]=m;
  for(int b=0;b<K;b++) if(m>>b&1){
    for(int a=0;a<b;a++) if(m>>a&1){ if(!((a+b)&1)) n.all|=1<<((a+b)/2); int N=(b-a)*(b-a); for(int e=0;e<K;e++){ int q=isq(N-(e-a)*(e-a)); if(q>0&&x+q<W) n.f[x+q]|=1<<e; q=isq(N-(e-b)*(e-b)); if(q>0&&x+q<W) n.f[x+q]|=1<<e; } }
    for(int c=0;c<x;c++) for(int t=w[c];t;t&=t-1){ int a=__builtin_ctz(t),dx=x-c,dy=b-a; int N=dx*dx+dy*dy;
      for(int e=0;e<K;e++){ int q=isq(N-(e-a)*(e-a)); if(q>dx&&c+q<W&&dx*(e-a)!=q*dy) n.f[c+q]|=1<<e; q=isq(N-(e-b)*(e-b)); if(q>0&&x+q<W&&dx*(e-a)!=(dx+q)*dy) n.f[x+q]|=1<<e;
        int num=x*x-c*c+(e-b)*(e-b)-(e-a)*(e-a); if(num%(2*dx)==0){ int z=num/(2*dx); if(z>x&&z<W&&dx*(e-a)!=(z-c)*dy) n.f[z]|=1<<e; } } } }
  return true; }
bool clean(int c){ if(c<L||__builtin_popcount(w[c-1])!=1) return false; for(int i=2;i<=L;i++) if(w[c-i]!=w[c-1]) return false; return true; }
void rec(int c,int P,int s0){ nodes++; if(c>maxd) maxd=c; if(c>=CAP){ cnt["CAP reached"]++; if(cnt["CAP reached"]<4){ for(int i=0;i<c;i++) printf("%d ",w[i]); puts(" <- cap"); } return; }
  for(int m=0;m<(1<<K);m++){ int np=P+__builtin_popcount(m)-1; if(local){ if(np<lo||np>hi) continue; } else if(np<1||np>g(c+1)) continue;
    if(!place(c,m)) continue;
    if(clean(c+1)&&(local||c+1>=C0)){ char b[64]; if(local) sprintf(b,"from %d to %d delta %+d",s0,__builtin_ctz(m),np); else sprintf(b,"P=%d c=%d",np,c+1); cnt[b]++; if(out&&np>=keep){ for(int i=0;i<=c;i++) fputc(w[i]+1,out); fputc(0,out); } 
      if(local&&np>0&&cnt[b]<=3){ for(int i=0;i<=c;i++) printf("%d ",w[i]); printf(" <- %s\n",b); } continue; }
    rec(c+1,np,s0); } }
int main(int c,char**v){ memset(sqt,-1,sizeof sqt); for(int i=0;i*i<200000;i++) sqt[i*i]=i; local=!strcmp(v[1],"local"); L=atoi(v[2]); CAP=atoi(v[3]); W=CAP+1; memset(fr,0,sizeof fr);
  if(local){ lo=atoi(v[4]); hi=atoi(v[5]); if(c>7){ keep=atoi(v[6]); out=fopen(v[7],"wb"); } for(int r=0;r<K/2;r++){ memset(fr,0,sizeof fr); for(int i=0;i<L;i++) place(i,1<<r); ll n0=nodes; rec(L,0,r); fprintf(stderr,"r=%d nodes=%lld maxd=%d\n",r,nodes-n0,maxd); } }
  else { C0=atoi(v[4]); if(c>5) out=fopen(v[5],"wb"); rec(0,0,-1); }
  for(auto&p:cnt) printf("%s: %lld\n",p.first.c_str(),p.second); printf("nodes=%lld maxd=%d\n",nodes,maxd); }
