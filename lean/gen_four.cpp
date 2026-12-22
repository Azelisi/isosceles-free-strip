// Four rows: window of 7 columns plus 4 flags; potential and certificate for T(n,4) <= n+3.
// Usage: gen_four 256 > IsoStrip/Four/Data.lean ; gen_four 256 tight.lean writes the cdata/sdata
// definitions of IsoStrip/Four/TightData.lean.
#include <cstdio>
#ifdef _WIN32
#include <io.h>
#include <fcntl.h>
#endif
#include <cstdlib>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <string>
using namespace std;
typedef unsigned long long u64;
static bool iso(int ax,int ay,int bx,int by,int cx,int cy){
  long cr=(long)(bx-ax)*(cy-ay)-(long)(by-ay)*(cx-ax); if(!cr) return false;
  long ab=(long)(ax-bx)*(ax-bx)+(long)(ay-by)*(ay-by), ac=(long)(ax-cx)*(ax-cx)+(long)(ay-cy)*(ay-cy), bc=(long)(bx-cx)*(bx-cx)+(long)(by-cy)*(by-cy);
  return ab==ac||ab==bc||ac==bc;}
int feat(int m){return (m>>1&1)|(((m&5)==5)<<1)|((m>>2&1)<<2)|(((m&10)==10)<<3);}
u64 nextKey(u64 k,int c){u64 w=k&0xFFFFFF; u64 f=k>>24; return (w>>4)|((u64)c<<20)|((f|feat(w&15))<<24);}
// witness for (k,c): -1 none; else w code: 0..3 flag kill, 4+p1+32p2+1024p3 triangle
int witness(u64 k,int c){int f=k>>24;
  if((f&1)&&(c&5)==5) return 0; if((f&2)&&(c&2)) return 1; if((f&4)&&(c&10)==10) return 2; if((f&8)&&(c&4)) return 3;
  int P[28],m=0; for(int col=0;col<6;col++){int mk=(k>>(4*col))&15; for(int y=0;y<4;y++) if(mk>>y&1) P[m++]=4*col+y;}
  int Q[4],q=0; for(int y=0;y<4;y++) if(c>>y&1) Q[q++]=24+y;
  for(int t=0;t<q;t++){ for(int a=0;a<m;a++)for(int b=a+1;b<m;b++) if(iso(P[a]/4,P[a]%4,P[b]/4,P[b]%4,6,Q[t]%4)) return 4+P[a]+32*P[b]+1024*Q[t];
    for(int u=t+1;u<q;u++) for(int a=0;a<m;a++) if(iso(P[a]/4,P[a]%4,6,Q[t]%4,6,Q[u]%4)) return 4+P[a]+32*Q[t]+1024*Q[u]; }
  for(int a=0;a<q;a++)for(int b=a+1;b<q;b++)for(int d=b+1;d<q;d++) if(iso(6,Q[a]%4,6,Q[b]%4,6,Q[d]%4)) return 4+Q[a]+32*Q[b]+1024*Q[d];
  return -1;}
int main(int argc,char**argv){
#ifdef _WIN32
  _setmode(_fileno(stdout), _O_BINARY);
#endif
  int BS=atoi(argv[1]);
  unordered_map<u64,int> id; vector<u64> st; id[0]=0; st.push_back(0);
  vector<vector<int>> ent;
  for(size_t i=0;i<st.size();i++){ vector<int> e(16); for(int c=0;c<16;c++){int w=witness(st[i],c); if(w>=0){e[c]=2*w+1; continue;}
      u64 ns=nextKey(st[i],c); auto it=id.find(ns); int j; if(it==id.end()){j=st.size(); id[ns]=j; st.push_back(ns);} else j=it->second; e[c]=2*j;}
    ent.push_back(e);}
  int N=st.size(); vector<int> phi(N,0);
  for(int it=0;it<1000;it++){bool ch=false; for(int i=0;i<N;i++){int b=0; for(int c=0;c<16;c++) if(ent[i][c]%2==0){int g=__builtin_popcount(c)-1+phi[ent[i][c]/2]; if(g>b)b=g;} if(b!=phi[i]){phi[i]=b;ch=true;}} if(!ch)break;}
  fprintf(stderr,"N=%d phi0=%d\n",N,phi[0]);
  if(argc>2){ // tight-case data
    auto walk=[&](const vector<int>&w)->int{int i=0; for(int c:w){int e=ent[i][c]; if(e&1) return -1; i=e/2;} return i;};
    struct Pat{int h,r; vector<int> T; bool operator==(const Pat&o)const{return h==o.h&&r==o.r&&T==o.T;}};
    auto pm=[&](const Pat&P,int L,int x)->int{ if(x==1) return P.h; if(x+(int)P.T.size()<=L) return P.r; int k=x+P.T.size()-L-1; return k<(int)P.T.size()?P.T[k]:0;};
    auto word=[&](const Pat&P,int L){vector<int> w; for(int x=1;x<=L;x++) w.push_back(pm(P,L,x)); return w;};
    auto ps=[&](const Pat&P){string s="("+to_string(P.h)+", "+to_string(P.r)+", ["; for(size_t k=0;k<P.T.size();k++){if(k)s+=", "; s+=to_string(P.T[k]);} return s+"])";};
    auto triCode=[&](const vector<int>&w)->int{ int L1=w.size(); vector<int> X,Y; for(int x=0;x<L1;x++) for(int y=0;y<4;y++) if(w[x]>>y&1){X.push_back(x+1);Y.push_back(y);}
      int m=X.size(); for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++){ if(X[c]!=L1) continue; if(iso(X[a],Y[a],X[b],Y[b],X[c],Y[c])) return 4+(4*(X[a]-1)+Y[a])+64*(4*(X[b]-1)+Y[b])+4096*(4*(X[c]-1)+Y[c]);} return -1;};
    const int L0=11;
    vector<Pat> sp[2];
    for(int r:{2,4}){ sp[1].push_back(Pat{9,r,{}}); for(auto T:vector<vector<int>>{{},{1},{8}}) sp[0].push_back(Pat{9,r,T}); }
    auto sidx=[&](const Pat&P,int par){int a=walk(word(P,40+par)), b=walk(word(P,42+par)); if(a!=b||a<0){fprintf(stderr,"sidx mismatch\n"); exit(1);} return a;};
    FILE*out=fopen(argv[2],"wb");
    vector<vector<pair<Pat,int>>> cp(L0); cp[0].push_back({Pat{0,0,{}},0});
    fprintf(out,"def cdata : Nat -> List (Pat × Nat × List Nat)\n");
    for(int L=0;L<L0;L++){
      fprintf(out,"  | %d => [",L);
      for(size_t q=0;q<cp[L].size();q++){ auto [P,i]=cp[L][q]; vector<int> act(16);
        if(L>=2 && phi[i]==0) fprintf(stderr,"complete concrete L=%d\n",L);
        for(int c=0;c<16;c++){ int e=ent[i][c]; if(e&1){act[c]=2; continue;} int j=e/2;
          if(__builtin_popcount(c)+phi[j]!=phi[i]+1){act[c]=1; continue;}
          Pat Q= L==0? Pat{c,0,{}} : Pat{P.h,0,P.T}; if(L>0) Q.T.push_back(c);
          int tc=triCode(word(Q,L+1)); if(tc>=0){act[c]=tc; continue;}
          act[c]=0;
          if(L+1<L0){ bool f=false; for(auto&pr:cp[L+1]) if(pr.first==Q){f=true; if(pr.second!=j){fprintf(stderr,"idx clash\n");exit(1);}} if(!f) cp[L+1].push_back({Q,j}); }
          else { bool f=false; for(auto&P2:sp[1]) if(word(P2,L0)==word(Q,L0)){ if(sidx(P2,1)!=j){fprintf(stderr,"sym idx mismatch\n"); exit(1);} f=true;} if(!f){fprintf(stderr,"L0 word not symbolic\n"); exit(1);} }
        }
        if(q) fprintf(out,",\n      "); fprintf(out,"(%s, %d, [",ps(P).c_str(),i); for(int c=0;c<16;c++) fprintf(out,"%s%d",c?", ":"",act[c]); fprintf(out,"])");
      }
      fprintf(out,"]\n"); fprintf(stderr,"L=%d patterns=%zu\n",L,cp[L].size());
    }
    fprintf(out,"  | _ => []\n\ndef sdata : Nat -> List (Pat × Nat × List Nat)\n");
    for(int par=0;par<2;par++){ fprintf(out,"  | %d => [",par);
      for(size_t q=0;q<sp[par].size();q++){ Pat P=sp[par][q]; int i=sidx(P,par); vector<int> act(16);
        if(phi[i]==0) fprintf(stderr,"complete symbolic\n");
        for(int c=0;c<16;c++){ int e=ent[i][c]; if(e&1){act[c]=2; continue;} int j=e/2;
          if(__builtin_popcount(c)+phi[j]!=phi[i]+1){act[c]=1; continue;}
          Pat Q=P; if(!(P.T.empty()&&c==P.r)) Q.T.push_back(c);
          bool f=false; for(auto&P2:sp[1-par]) if(P2==Q){ if(sidx(P2,1-par)!=j){fprintf(stderr,"snext idx mismatch\n"); exit(1);} f=true;}
          if(f){act[c]=0; continue;}
          bool al=false; if(par==0) for(int y=0;y<4;y++) if((P.h>>y&1)&&(c>>y&1)&&(P.r&~(1<<y)&15)) al=true;
          if(al){act[c]=3; continue;}
          fprintf(stderr,"UNHANDLED par=%d %s c=%d tri=%d\n",par,ps(P).c_str(),c,triCode(word(Q,41+par)));
          act[c]=99; }
        if(q) fprintf(out,",\n      "); fprintf(out,"(%s, %d, [",ps(P).c_str(),i); for(int c=0;c<16;c++) fprintf(out,"%s%d",c?", ":"",act[c]); fprintf(out,"])");
      }
      fprintf(out,"]\n"); }
    fprintf(out,"  | _ => []\n"); fclose(out); return 0;
  }
  // records: key 28 bits, phi 2 bits, 16 entries of 18 bits
  int NB=(N+BS-1)/BS;
  printf("/-! Certificate data for four rows, generated by `gen_four.cpp`. -/\n\nnamespace IsoStrip\nnamespace Four\n\ndef NSTATES : Nat := %d\n\n",N);
  for(int b=0;b<NB;b++){
    // big number as bit vector -> decimal via base 1e9 arithmetic
    int RB=318; int bits=RB*BS; vector<u64> W((bits+63)/64+1,0);
    auto put=[&](int pos,u64 v,int len){for(int t=0;t<len;t++) if(v>>t&1) W[(pos+t)/64]|=1ULL<<((pos+t)%64);};
    for(int t=0;t<BS;t++){int i=b*BS+t; if(i>=N) break; int base=RB*t; put(base,st[i],28); put(base+28,phi[i],2); for(int c=0;c<16;c++) put(base+30+18*c,ent[i][c],18);}
    // to decimal
    vector<unsigned> limbs; // base 1e9 little endian
    for(int wi=W.size()-1;wi>=0;wi--){ for(int half=1;half>=0;half--){ u64 v=(W[wi]>>(32*half))&0xFFFFFFFFULL; u64 carry=v; for(size_t l=0;l<limbs.size();l++){u64 x=(u64)limbs[l]*4294967296ULL+carry; limbs[l]=x%1000000000ULL; carry=x/1000000000ULL;} while(carry){limbs.push_back(carry%1000000000ULL); carry/=1000000000ULL;} } }
    printf("def B%d : Nat := ",b);
    if(limbs.empty()) printf("0"); else {printf("%u",limbs.back()); for(int l=(int)limbs.size()-2;l>=0;l--) printf("%09u",limbs[l]);}
    printf("\n\n");
  }
  printf("def blocks : List Nat := ["); for(int b=0;b<NB;b++) printf("%sB%d",b?", ":"",b); printf("]\n\nend Four\nend IsoStrip\n");
}
