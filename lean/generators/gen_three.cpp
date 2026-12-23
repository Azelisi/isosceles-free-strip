// Three rows: the potential and the witnesses (PHI, WIT) of IsoStrip/Three/Upper.lean; prints two numbers.
#include <cstdio>
#include <vector>
#include <string>
using namespace std;
static inline bool iso(int ax,int ay,int bx,int by,int cx,int cy){
  long cr=(long)(bx-ax)*(cy-ay)-(long)(by-ay)*(cx-ax); if(!cr) return false;
  long ab=(long)(ax-bx)*(ax-bx)+(long)(ay-by)*(ay-by), ac=(long)(ax-cx)*(ax-cx)+(long)(ay-cy)*(ay-cy), bc=(long)(bx-cx)*(bx-cx)+(long)(by-cy)*(by-cy);
  return ab==ac||ab==bc||ac==bc;}
// big number as vector of bits -> decimal
string toDec(vector<int>&bits){ // little-endian bits
  vector<unsigned> limbs((bits.size()+31)/32,0); for(size_t i=0;i<bits.size();i++) if(bits[i]) limbs[i/32]|=1u<<(i%32);
  string out; while(true){bool zero=true;for(unsigned l:limbs)if(l){zero=false;break;} if(zero)break; unsigned long long rem=0;
    for(int i=limbs.size()-1;i>=0;i--){unsigned long long cur=(rem<<32)|limbs[i]; limbs[i]=cur/10; rem=cur%10;} out.push_back('0'+rem);}
  if(out.empty())out="0"; return string(out.rbegin(),out.rend());}
int main(){int N=4096;vector<int>phi(N,0);
  auto win=[](int s,int c,int*w){for(int i=0;i<4;i++)w[i]=(s>>(3*i))&7;w[4]=c;};
  auto findIso=[](int*w,int&wa,int&wb,int&wc)->bool{int X[15],Y[15],I[15],m=0;for(int i=0;i<5;i++)for(int y=0;y<3;y++)if(w[i]>>y&1){X[m]=i;Y[m]=y;I[m]=i*3+y;m++;}
    for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int c=0;c<m;c++)if(iso(X[a],Y[a],X[b],Y[b],X[c],Y[c])){wa=I[a];wb=I[b];wc=I[c];return true;}return false;};
  for(int it=0;it<100;it++){bool ch=false;for(int s=0;s<N;s++){int w[5],a,b,c2;int best=0;for(int c=0;c<8;c++){win(s,c,w);if(findIso(w,a,b,c2))continue;int ns=(s>>3)|(c<<9);int g=__builtin_popcount(c)-1+phi[ns];if(g>best)best=g;}if(best!=phi[s]){phi[s]=best;ch=true;}}if(!ch)break;}
  vector<int> pb(2*N,0); for(int s=0;s<N;s++){pb[2*s]=phi[s]&1;pb[2*s+1]=phi[s]>>1&1;}
  vector<int> wb(12*8*N,0); int fails=0;
  for(int s=0;s<N;s++)for(int c=0;c<8;c++){int ns=(s>>3)|(c<<9); if(__builtin_popcount(c)+phi[ns]<=phi[s]+1) continue; fails++; int w[5],a,b,c2; win(s,c,w); if(!findIso(w,a,b,c2)){fprintf(stderr,"BAD %d %d\n",s,c);return 1;}
    int code=a|(b<<4)|(c2<<8); int base=12*(8*s+c); for(int k=0;k<12;k++) wb[base+k]=code>>k&1;}
  fprintf(stderr,"fails=%d\n",fails);
  printf("%s\n%s\n",toDec(pb).c_str(),toDec(wb).c_str());}
