// Three rows, odd n: the patterns cdata and sdata of IsoStrip/Three/Odd.lean; writes odd_data.lean.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <algorithm>
using namespace std;
static inline bool iso(int ax,int ay,int bx,int by,int cx,int cy){
  long cr=(long)(bx-ax)*(cy-ay)-(long)(by-ay)*(cx-ax); if(!cr) return false;
  long ab=(long)(ax-bx)*(ax-bx)+(long)(ay-by)*(ay-by), ac=(long)(ax-cx)*(ax-cx)+(long)(ay-cy)*(ay-cy), bc=(long)(bx-cx)*(bx-cx)+(long)(by-cy)*(by-cy);
  return ab==ac||ab==bc||ac==bc;}
int phi[4096]; bool okw[4096][8];
const char* NM="EabdCecF";
struct Pat{int h,r; vector<int> T; bool operator==(const Pat&o)const{return h==o.h&&r==o.r&&T==o.T;}};
int pmask(const Pat&P,int L,int x){ if(x==1) return P.h; if(x+(int)P.T.size()<=L) return P.r; int i=x+P.T.size()-L-1; return i<(int)P.T.size()?P.T[i]:0;}
int cstate(const Pat&P,int L){int s=0; for(int k=0;k<4;k++){int x=L-3+k; int m=x>=1?pmask(P,L,x):0; s|=m<<(3*k);} return s;}
string patStr(const Pat&P){string s="("+to_string(P.h)+", "+to_string(P.r)+", ["; for(size_t i=0;i<P.T.size();i++){if(i)s+=", "; s+=to_string(P.T[i]);} return s+"])";}
bool tri(vector<int>&w,int&code,bool absolute){ // find iso triangle containing last column; w 1-based columns w[0..L]
  int L1=w.size(); vector<int>X,Y; for(int i=0;i<L1;i++)for(int y=0;y<3;y++)if(w[i]>>y&1){X.push_back(i+1);Y.push_back(y);}
  int m=X.size(); for(int a=0;a<m;a++)for(int b=a+1;b<m;b++)for(int c=b+1;c<m;c++){ if(X[c]!=L1) continue; if(iso(X[a],Y[a],X[b],Y[b],X[c],Y[c])){
     int p1=3*(X[a]-1)+Y[a],p2=3*(X[b]-1)+Y[b],p3=3*(X[c]-1)+Y[c]; code=2+p1+32*p2+1024*p3; return true;}}
  return false;}
bool fullValidNew(vector<int>&w){int code; return !tri(w,code,true);}
int main(){
  for(int s=0;s<4096;s++)for(int c=0;c<8;c++){int ww[5];for(int i=0;i<4;i++)ww[i]=(s>>(3*i))&7;ww[4]=c;int X[15],Y[15],mm=0;for(int i=0;i<5;i++)for(int y=0;y<3;y++)if(ww[i]>>y&1){X[mm]=i;Y[mm]=y;mm++;}
    bool bad=false;for(int a=0;a<mm&&!bad;a++)for(int b=a+1;b<mm&&!bad;b++)for(int d=b+1;d<mm;d++)if(iso(X[a],Y[a],X[b],Y[b],X[d],Y[d])){bad=true;break;} okw[s][c]=!bad;}
  for(int it=0;it<100;it++){bool ch=false;for(int s=0;s<4096;s++){int b=0;for(int c=0;c<8;c++)if(okw[s][c]){int g=__builtin_popcount(c)-1+phi[(s>>3)|(c<<9)];if(g>b)b=g;}if(b!=phi[s]){phi[s]=b;ch=true;}}if(!ch)break;}
  // symbolic patterns
  vector<Pat> sp[2];
  for(int f=0;f<2;f++){int h=f?6:3,r=f?1:4; auto R=[&](string t){Pat P{h,r,{}}; for(char ch:t){int m=strchr(NM,ch)-NM; if(f){m=((m&1)<<2)|(m&2)|((m>>2)&1);} P.T.push_back(m);} return P;};
    for(string t:{"dE","E",""}) sp[1].push_back(R(t));
    for(string t:{"dEE","dEa","Ec","E","a","b","d",""}) sp[0].push_back(R(t));}
  // concrete phase: words of length L (valid tight iso-free prefixes)
  vector<vector<Pat>> cp(10);
  cp[0].push_back(Pat{0,0,{}});
  FILE*out=fopen("odd_data.lean","w");
  fprintf(out,"def cdata : ℕ → List (Pat × List ℕ)\n");
  int ccount=0;
  for(int L=0;L<=8;L++){
    // build next level list first
    vector<pair<Pat,vector<int>>> rows;
    for(auto&P:cp[L]){vector<int> acts(8);
      int s=cstate(P,L);
      for(int c=0;c<8;c++){
        Pat Q = (L==0)? Pat{c,0,{}} : Pat{P.h,0,P.T}; if(L>0) Q.T.push_back(c);
        int ns=cstate(Q,L+1);
        bool tight = (__builtin_popcount(c)+phi[ns]==phi[s]+1);
        vector<int> w; for(int x=1;x<=L+1;x++) w.push_back(pmask(Q,L+1,x));
        int code; bool hasTri=tri(w,code,true);
        if(tight && !hasTri){ // valid
          acts[c]=0; if(L+1<=8){ if(find(cp[L+1].begin(),cp[L+1].end(),Q)==cp[L+1].end()) cp[L+1].push_back(Q);} 
          else { bool ok=false; for(auto&P2:sp[1]){bool eq=true; for(int x=1;x<=9;x++) if(pmask(P2,9,x)!=pmask(Q,9,x)) eq=false; if(eq) ok=true;} if(!ok){fprintf(stderr,"L9 word not symbolic!\n");} }
        } else if(!tight) acts[c]=1; else acts[c]=code;
        ccount++;
      }
      rows.push_back({P,acts});}
    fprintf(out,"  | %d => [",L);
    for(size_t i=0;i<rows.size();i++){ if(i) fprintf(out,",\n      "); fprintf(out,"(%s, [",patStr(rows[i].first).c_str()); for(int c=0;c<8;c++) fprintf(out,"%s%d",c?", ":"",rows[i].second[c]); fprintf(out,"])");}
    fprintf(out,"]\n");
    fprintf(stderr,"L=%d patterns=%zu\n",L,cp[L].size());
  }
  fprintf(out,"  | _ => []\n\n");
  // symbolic data
  fprintf(out,"def sdata : ℕ → List (Pat × List ℕ)\n");
  for(int par=0;par<2;par++){
    fprintf(out,"  | %d => [",par); int L=40+par;
    for(size_t i=0;i<sp[par].size();i++){ auto&P=sp[par][i]; vector<int> acts(8);
      int s=cstate(P,L);
      for(int c=0;c<8;c++){
        Pat Q=P; if(!(P.T.empty()&&c==P.r)) Q.T.push_back(c);
        bool inN=find(sp[1-par].begin(),sp[1-par].end(),Q)!=sp[1-par].end();
        int ns=(s>>3)|(c<<9); bool tight=__builtin_popcount(c)+phi[ns]==phi[s]+1;
        if(inN){acts[c]=0; continue;}
        if(!tight){acts[c]=1; continue;}
        if(!okw[s][c]){ int ww[5];for(int k=0;k<4;k++)ww[k]=(s>>(3*k))&7;ww[4]=c; int K[15],X[15],Y[15],mm=0; for(int j=0;j<5;j++)for(int y=0;y<3;y++)if(ww[j]>>y&1){K[mm]=3*j+y;X[mm]=j;Y[mm]=y;mm++;}
          int code=-1; for(int a=0;a<mm&&code<0;a++)for(int b=a+1;b<mm&&code<0;b++)for(int d=b+1;d<mm;d++)if(iso(X[a],Y[a],X[b],Y[b],X[d],Y[d])){code=3+K[a]+16*K[b]+256*K[d];break;}
          acts[c]=code; continue;}
        bool al=false; if(par==0) for(int y=0;y<3;y++) if((P.h>>y&1)&&(c>>y&1)&&(P.r&~(1<<y)&7)) al=true;
        if(al){acts[c]=2; continue;}
        fprintf(stderr,"UNHANDLED par=%d i=%zu c=%d\n",par,i,c); acts[c]=99;
      }
      if(i) fprintf(out,",\n      "); fprintf(out,"(%s, [",patStr(P).c_str()); for(int c=0;c<8;c++) fprintf(out,"%s%d",c?", ":"",acts[c]); fprintf(out,"])");
      if(phi[s]==0) fprintf(stderr,"complete symbolic par=%d i=%zu\n",par,i);
    }
    fprintf(out,"]\n");
  }
  fprintf(out,"  | _ => []\n");
  // complete concrete
  for(int L=0;L<=8;L++) for(auto&P:cp[L]) if(phi[cstate(P,L)]==0) fprintf(stderr,"complete concrete L=%d\n",L);
  fclose(out);
}
