// splits the search for the first run into ranges of 18-column prefixes; writes IsoStrip/Five/First<i>.lean
// g++ -O2 -std=c++17 -o gen_five_first gen_five_first.cpp && ./gen_five_first 8000 4 write   (nodes per theorem, theorems per file; without "write" only the counts are printed)
#include <bits/stdc++.h>
using namespace std; int K=5,g5[]={0,4,3,3,3,3,3,3,4,3,4,3,3,2,3,2,2,3,2,3,2,3};int g(int n){return n<22?g5[n]:2;}
struct T{int o1,m1,o2,m2;};vector<T> tr[5];int pr[32],w[64],c[64];typedef unsigned long long u64;typedef unsigned __int128 K6;const int D=18;map<K6,long> cost;K6 key;
string S(K6 x){if(!x)return "0";string s;while(x){s+=char('0'+(int)(x%10));x/=10;}reverse(s.begin(),s.end());return s;}
bool iso(int ax,int ay,int bx,int by,int cx,int cy){int cr=(bx-ax)*(cy-ay)-(by-ay)*(cx-ax);if(!cr)return 0;auto d=[](int x,int y){return x*x+y*y;};int p=d(ax-bx,ay-by),q=d(ax-cx,ay-cy),r=d(bx-cx,by-cy);return p==q||p==r||q==r;}
bool bad(int L,int m){auto W=[&](int o){return o==0?m:o<L?w[L-o]:0;};
 for(int y=0;y<K;y++)if(m>>y&1){for(auto&t:tr[y])if((W(t.o1)&t.m1)&&(W(t.o2)&t.m2))return 1;for(int o=2;o<L;o+=2)if((W(o)>>y&1)&&(W(o/2)&~(1<<y)))return 1;}
 for(int i=1;i<L;i++)if((pr[m]&w[i])||(pr[w[i]]&m))return 1;return 0;}
bool clean(int L){return L>=22&&w[L]==w[L-1]&&w[L]==w[L-2]&&w[L]==w[L-3]&&__builtin_popcount(w[L])==1;}
void go(int L){if(L<=D){key=0;for(int i=1;i<=D;i++)key=key*32+(i<=L?w[i]:0);}cost[key]++;
 if(clean(L))return;for(int m=0;m<32;m++){int M=L+1,cc=c[L]+__builtin_popcount(m);if(cc<M+1||cc>M+g(M)||bad(M,m))continue;w[M]=m;c[M]=cc;go(M);}}
int main(int a,char**v){long T0=atol(v[1]);int per=atoi(v[2]);
 for(int y=0;y<K;y++)for(int o1=0;o1<16;o1++)for(int y1=0;y1<K;y1++)for(int o2=o1;o2<16;o2++)for(int y2=0;y2<K;y2++){if(o1==0&&y1>=y)continue;if(o2==o1&&y2<=y1)continue;if(o2==0&&y2>=y)continue;if(iso(0,y,-o1,y1,-o2,y2))tr[y].push_back({o1,1<<y1,o2,1<<y2});}
 for(int z=0;z<32;z++)for(int y=0;y<K;y++)for(int d=1;y-d>=0&&y+d<K;d++)if((z>>(y-d)&1)&&(z>>(y+d)&1))pr[z]|=1<<y;
 go(0);long tot=0,mx=0;vector<pair<K6,K6>> R;K6 lo=0,last=0;long acc=0;const K6 TOP=((K6)1<<(5*D))-1;
 for(auto&p:cost){tot+=p.second;mx=max(mx,p.second);if(acc&&acc+p.second>T0){R.push_back({lo,last});lo=last+1;acc=0;}acc+=p.second;last=p.first;}R.push_back({lo,TOP});
 printf("prefixes %zu nodes %ld max %ld ranges %zu\n",cost.size(),tot,mx,R.size());if(a<4)return 0;
 int nf=0;for(size_t i=0;i<R.size();i+=per,nf++){ofstream f("IsoStrip/Five/First"+to_string(nf)+".lean");f<<"import IsoStrip.Five.FarDefs\n\nnamespace IsoStrip\nnamespace Five\n\nset_option maxRecDepth 100000\n\n";for(size_t j=i;j<min(R.size(),i+per);j++)f<<"theorem first"<<j<<" : chunkF "<<S(R[j].first)<<" "<<S(R[j].second)<<" = true := by decide +kernel\n";f<<"\nend Five\nend IsoStrip\n";}
 ofstream f("IsoStrip/Five/FirstAll.lean");for(int i=0;i<nf;i++)f<<"import IsoStrip.Five.First"<<i<<"\n";f<<"\n/-! # Five rows: the ranges of the search for the first run -/\n\nnamespace IsoStrip\nnamespace Five\n\ntheorem first_all (k : ℕ) (hk : k < "<<S(TOP+1)<<") : ∃ lo hi, lo ≤ k ∧ k ≤ hi ∧ chunkF lo hi = true := by\n";
 for(size_t j=0;j+1<R.size();j++)f<<"  rcases Nat.lt_or_ge k "<<S(R[j].second+1)<<" with h | h"<<j<<"\n  · exact ⟨"<<S(R[j].first)<<", "<<S(R[j].second)<<", by omega, by omega, first"<<j<<"⟩\n";
 f<<"  exact ⟨"<<S(R.back().first)<<", "<<S(R.back().second)<<", by omega, by omega, first"<<R.size()-1<<"⟩\n\nend Five\nend IsoStrip\n";}
