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

struct T{ int ch[64]; bool end; T(){ memset(ch,0,sizeof ch); end=false; } }; vector<T> tr[6], tl[6][4];
bool clean(int c){ if(c<L||__builtin_popcount(w[c-1])!=1) return false; for(int i=2;i<=6;i++) if(w[c-i]!=w[c-1]) return false; return true; }
int flip(int m){ int r=0; for(int i=0;i<K;i++) if(m>>i&1) r|=1<<(K-1-i); return r; }
void ins(vector<T>&t,const vector<int>&w){ int v=0; for(int m:w){ if(!t[v].ch[m]){ int id=t.size(); t[v].ch[m]=id; t.push_back(T()); } v=t[v].ch[m]; } t[v].end=true; }
vector<vector<int>> load(const char*f){ vector<vector<int>> R; vector<int> cur; FILE*in=fopen(f,"rb"); int ch; while((ch=fgetc(in))!=EOF){ if(ch) cur.push_back(ch-1); else { R.push_back(cur); cur.clear(); } } fclose(in); return R; }
int exs(const vector<int>&w){ int s=0; for(int m:w) s+=__builtin_popcount(m)-1; return s; }

int TG=4,P0,maxm; ll st[4][20][400]; map<int,ll> found; map<int,string> ex; vector<int> cur;
string str(int n){ string s; for(int i=0;i<n;i++){ s+=" "; if(!w[i]) s+="_"; for(int y=0;y<K;y++) if(w[i]>>y&1) s+=char('0'+y); } return s; }
FILE*sets;
void tail(vector<T>&t,int v,int c){ if(t[v].end){ found[c]++; ex[c]=str(c); if(sets) fprintf(sets,"%d%s\n",c,str(c).c_str()); }
  if(c>=CAP) return; for(int q=0;q<64;q++) if(t[v].ch[q]&&place(c,q)){ nodes++; tail(t,t[v].ch[q],c+1); } }
void go(int c,int r,int P,int m);
void exc(int c,int v,int r0,int P,int m){ T&t=tr[r0][v]; if(t.end){ go(c,__builtin_ctz(w[c-1]),P,m+1); return; } if(c>=CAP) return;
  for(int q=0;q<64;q++) if(t.ch[q]&&place(c,q)){ nodes++; exc(c+1,t.ch[q],r0,P,m); } }
void freeS(int c,int r0,int P,int m,bool first){ if(c>=CAP) return; // any transition, excess between 1 and 3
  for(int q=0;q<64;q++){ int np=P+__builtin_popcount(q)-1; if(np<-1||np>5||(first&&q==(1<<r0))) continue; if(!place(c,q)) continue; nodes++;
    if(clean(c+1)) go(c+1,__builtin_ctz(q),np,m+1); else freeS(c+1,r0,np,m,false); } }
void go(int c,int r,int P,int m){ if(P<1||P>3) return; st[P][m][c]++; maxm=max(maxm,m); int e=TG-P; if(e>=1&&e<=P0) tail(tl[r][e],0,c);
  if(P0==2) exc(c,0,r,P,m); else freeS(c,r,P,m,true);
  if(c<CAP&&place(c,1<<r)){ nodes++; go(c+1,r,P,m); } }
int main(int c,char**v){ memset(sqt,-1,sizeof sqt); for(int i=0;i*i<200000;i++) sqt[i*i]=i; CAP=atoi(v[1]); W=CAP+1; P0=atoi(v[2]); if(c>3) sets=fopen(v[3],"wb");
  for(int r=0;r<6;r++){ tr[r].push_back(T()); for(int e=0;e<4;e++) tl[r][e].push_back(T()); }
  for(auto&e:load("exc.bin")) if(exs(e)==0&&e.size()>7){ int r=__builtin_ctz(e[0]); vector<int> t(e.begin()+6,e.end()); ins(tr[r],t); for(int&m:t) m=flip(m); ins(tr[5-r],t); 
    int q=__builtin_ctz(e.back()); vector<int> z(e.rbegin()+6,e.rend()); ins(tr[q],z); for(int&m:z) m=flip(m); ins(tr[5-q],z); }
  auto H=load("heads12.bin"); for(auto&h:H){ vector<int> t(h.rbegin()+6,h.rend()); ins(tl[__builtin_ctz(h.back())][exs(h)],t); }
  int hn=0; for(auto&h:H) if(exs(h)==P0){ if(__builtin_ctz(h.back())>=3) continue; hn++; memset(fr,0,sizeof(F)); bool ok=true; int x=0; for(int m:h) ok=ok&&place(x++,m); if(!ok) puts("bad head"); go(x,__builtin_ctz(h.back()),P0,0); }
  printf("P0=%d heads %d nodes %lld max transitions %d\n",P0,hn,nodes,maxm); for(int P=1;P<4;P++) for(int m=0;m<=maxm;m++){ ll s=0; for(int x=0;x<=CAP;x++) s+=st[P][m][x]; if(!s) continue; printf(" clean P=%d m=%d:",P,m); for(int x=CAP%10;x<=CAP;x+=10) printf(" %d:%lld",x,st[P][m][x]); puts(""); }
  for(auto&f:found) printf("FOUND n=%d: %lld  %s\n",f.first,f.second,ex[f.first].c_str()); puts("end"); }
