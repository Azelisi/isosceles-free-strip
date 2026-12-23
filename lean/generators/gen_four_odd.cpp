// Four rows: shapes for IsoStrip/Four/OddData.lean and EvenData.lean.
// Usage: gen_four_odd 36 9 IsoStrip/Four/OddData.lean 1 ; gen_four_odd 36 9 IsoStrip/Four/EvenData.lean 0 (last argument: parity of n)
// Search over prefixes of length <= 36 with slack <= 1 and the age rule, then closure of the shapes (H, r, s, T).
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef vector<int> V;
bool iso(int ax,int ay,int bx,int by,int cx,int cy){long cr=(long)(bx-ax)*(cy-ay)-(long)(by-ay)*(cx-ax); if(!cr)return false; auto d=[](long x,long y){return x*x+y*y;}; long p=d(ax-bx,ay-by),q=d(ax-cx,ay-cy),r=d(bx-cx,by-cy); return p==q||p==r||q==r;}
int feat(int m){return (m>>1&1)|(((m&5)==5)<<1)|((m>>2&1)<<2)|(((m&10)==10)<<3);}
bool dead(u64 k,int c){int f=k>>24;if((f&1)&&(c&5)==5)return 1;if((f&2)&&(c&2))return 1;if((f&4)&&(c&10)==10)return 1;if((f&8)&&(c&4))return 1;vector<array<int,2>>P;for(int x=0;x<6;x++)for(int y=0;y<4;y++)if(k>>(4*x+y)&1)P.push_back({x,y});size_t m=P.size();for(int y=0;y<4;y++)if(c>>y&1)P.push_back({6,y});for(size_t a=0;a<P.size();a++)for(size_t b=a+1;b<P.size();b++)for(size_t d=max(b+1,m);d<P.size();d++)if(iso(P[a][0],P[a][1],P[b][0],P[b][1],P[d][0],P[d][1]))return 1;return 0;}
vector<array<int,16>> e; vector<int> phi;
int pc(int m){return __builtin_popcount(m);}
bool aK(int c,int m,int b){for(int y=0;y<4;y++)if((c>>y&1)&&(b>>y&1)&&(m&~(1<<y)))return 1;return 0;}
// w: last column first
bool near(const V&w,int c){for(size_t j=1;2*j<=w.size();j++)if(aK(c,w[j-1],w[2*j-1]))return 1;
 if(w.size()>=9)for(int y:{0,3})if(c>>y&1){int z=3-y;if((w[4]>>y&1)&&(w[8]>>z&1))return 1;if((w[3]>>z&1)&&(w[8]>>z&1))return 1;}return 0;}
int A=10,QN=1;
struct Sh{V H;int r,s;V T;int i,sl,ag;bool operator<(const Sh&o)const{return tie(H,r,s,T,i,sl,ag)<tie(o.H,o.r,o.s,o.T,o.i,o.sl,o.ag);}};
string str(const Sh&S){string o;char b[40];auto p=[&](const V&v){for(int x:v){sprintf(b,"%X ",x);o+=b;}};p(S.H);sprintf(b,"| %X* %X* | ",S.r,S.s);o+=b;p(S.T);sprintf(b," i%d s%d a%d",S.i,S.sl,S.ag);o+=b;return o;}
bool single(int m){return pc(m)==1;}
bool killSh(const Sh&S,int c,int par1){ // par1 = parity of new length
 V w(S.T.rbegin(),S.T.rend());int J=S.r==S.s?2*A:A;for(int k=0;k<J;k++)w.push_back(S.s);if(near(w,c))return 1;
 if(S.H.size()<=18&&S.T.size()<=17)for(size_t p=1;p<=S.H.size();p++)if((p&1)==par1)for(int y=0;y<4;y++)if((c>>y&1)&&(S.H[p-1]>>y&1)&&S.r!=(1<<y)&&S.s!=(1<<y))return 1;
 if(S.r!=S.s&&S.T.size()<=8&&(c&S.r))return 1;return 0;}
int main(int ac,char**av){int L0=atoi(av[1]);A=atoi(av[2]);if(ac>4)QN=atoi(av[4]);int MAXAGE=14;
 unordered_map<u64,int>id;vector<u64>st{0};id[0]=0;
 for(size_t i=0;i<st.size();i++){array<int,16>r;for(int m=0;m<16;m++){r[m]=-1;u64 k=st[i];if(dead(k,m))continue;u64 n=((k&0xFFFFFF)>>4)|((u64)m<<20)|((((k>>24)|feat(k&15)))<<24);auto it=id.emplace(n,st.size());if(it.second)st.push_back(n);r[m]=it.first->second;}e.push_back(r);}
 phi.assign(st.size(),0);for(bool ch=true;ch;){ch=false;for(size_t i=0;i<st.size();i++){int b=0;for(int m=0;m<16;m++)if(e[i][m]>=0)b=max(b,pc(m)-1+phi[e[i][m]]);if(b!=phi[i])phi[i]=b,ch=true;}}
 struct N{V w;int i,sl,ag;};vector<N>cur{{{},0,0,0}};size_t tot=0;
 auto adv=[&](int i,int sl,int ag,int c,int L1,int&j,int&s2,int&a2){j=e[i][c];if(j<0)return false;s2=sl+phi[i]+1-pc(c)-phi[j];if(s2>1)return false;a2=ag?ag+1:((L1%2!=QN&&s2+phi[j]>=3)?1:0);if(a2>MAXAGE)return false;return true;};
 for(int L=0;L<L0;L++){vector<N>nx;tot+=cur.size();for(auto&q:cur)for(int c=0;c<16;c++){int j,s2,a2;if(!adv(q.i,q.sl,q.ag,c,L+1,j,s2,a2))continue;if(near(q.w,c))continue;if((L+1)%2==QN&&L+1>=14&&QN==1&&s2+phi[j]==1)printf("COMPLETE L=%d\n",L+1);N n{q.w,j,s2,a2};n.w.insert(n.w.begin(),c);nx.push_back(n);}cur.swap(nx);printf("L=%d %zu | ",L+1,cur.size());}
 printf("\ntotal nodes %zu\n",tot);
 set<Sh> D[2];deque<pair<Sh,int>>Q;int fail=0;
 auto add=[&](const Sh&S,int p){if(D[p].insert(S).second)Q.push_back({S,p});};
 for(auto&q:cur){V w(q.w.rbegin(),q.w.rend());vector<array<int,3>>R;for(size_t i=0;i<w.size();){size_t j=i;while(j<w.size()&&w[j]==w[i])j++;R.push_back({w[i],(int)i,(int)(j-i)});i=j;}
  bool ok=false;for(size_t k=0;k+1<R.size()&&!ok;k++)if(single(R[k][0])&&single(R[k+1][0])&&R[k][2]>=A&&R[k+1][2]>=A){int en=R[k+1][1]+R[k+1][2];add({V(w.begin(),w.begin()+R[k][1]),R[k][0],R[k+1][0],V(w.begin()+en,w.end()),q.i,q.sl,q.ag},L0&1);ok=true;}
  for(size_t k=0;k<R.size()&&!ok;k++)if(single(R[k][0])&&R[k][2]>=2*A){int en=R[k][1]+R[k][2];add({V(w.begin(),w.begin()+R[k][1]),R[k][0],R[k][0],V(w.begin()+en,w.end()),q.i,q.sl,q.ag},L0&1);ok=true;}
  if(!ok&&fail++<10){printf("NOFORM ");for(int x:w)printf("%X",x);printf(" ag%d\n",q.ag);}}
 printf("fail=%d initial shapes=%zu\n",fail,D[L0&1].size());
 int comp=0;size_t mh=0,mt=0;while(!Q.empty()){auto [S,p]=Q.front();Q.pop_front();mh=max(mh,S.H.size());mt=max(mt,S.T.size());if(S.T.size()>40){printf("LONG %s\n",str(S).c_str());break;}
  for(int c=0;c<16;c++){int j,s2,a2;if(!adv(S.i,S.sl,S.ag,c,1-p,j,s2,a2))continue;if(killSh(S,c,1-p))continue;Sh X=S;X.i=j;X.sl=s2;X.ag=a2;if(!(S.T.empty()&&c==S.s))X.T.push_back(c);
   if(S.r==S.s&&(int)X.T.size()==A&&single(c)&&all_of(X.T.begin(),X.T.end(),[&](int x){return x==c;})){X.s=c;X.T.clear();}
   if(1-p==QN&&s2+phi[j]==1){if(comp++<10)printf("COMPLETE %s\n",str(X).c_str());}
   add(X,1-p);}}
 printf("shapes even=%zu odd=%zu maxH=%zu maxT=%zu complete=%d\n",D[0].size(),D[1].size(),mh,mt,comp);
 if(ac>3){FILE*o=fopen(av[3],"wb");auto l=[&](const V&v,bool rev){V u=v;if(rev)reverse(u.begin(),u.end());string t="[";for(size_t k=0;k<u.size();k++){if(k)t+=", ";t+=to_string(u[k]);}return t+"]";};
  fprintf(o,"%s\n\n/-! Shapes for %s `n`, generated by `gen_four_odd.cpp`: `(H, r, s, T, i, sl, ag)`, the tail `T` last column first. -/\n\nnamespace IsoStrip\nnamespace Four\n%s",QN?"import Mathlib.Tactic":"import IsoStrip.Four.OddData",QN?"odd":"even",QN?"\nabbrev Sh := List Nat × Nat × Nat × List Nat × Nat × Nat × Nat\n":"");
  for(int p=0;p<2;p++){fprintf(o,"\ndef shapes%s%d : List Sh := [",QN?"":"E",p);bool f=false;for(auto&S:D[p]){fprintf(o,"%s\n  (%s, %d, %d, %s, %d, %d, %d)",f?",":"",l(S.H,0).c_str(),S.r,S.s,l(S.T,1).c_str(),S.i,S.sl,S.ag);f=true;}fprintf(o,"]\n");}
  fprintf(o,"\nend Four\nend IsoStrip\n");fclose(o);}
}
