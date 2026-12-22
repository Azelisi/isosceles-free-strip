#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
// Second program for the longest words with one point per column and neighbouring columns in different rows.
// Every pair of placed points closes all later cells that complete an isosceles triangle.
typedef long long ll;
int k; vector<vector<int>> closed; vector<int> w; int best=0; ll nodes=0, words=0; vector<int> bw;
static int root(ll v){ int r=0; while((ll)(r+1)*(r+1)<=v) r++; return r; }
vector<int> sq; // sq[v] = root of v or -1
const int H=1500;
void mark(int n,int s){ // pairs (i,n), cells in columns > n
    int y=w[n];
    for(int i=0;i<n;i++){
        int u=n-i,d=y-w[i]; ll N=(ll)u*u+d*d;
        for(int e=0;e<k;e++){
            // apex n: distance^2 N from (n,y)
            ll r=N-(ll)(e-y)*(e-y); if(r>0&&sq[r]>0){ int c=n+sq[r]; if((ll)u*(e-y)!=(ll)sq[r]*d) closed[c][e]+=s; }
            // apex i: distance^2 N from (i,w[i])
            r=N-(ll)(e-w[i])*(e-w[i]); if(r>0&&sq[r]>u){ int c=i+sq[r]; if((ll)u*(e-w[i])!=(ll)sq[r]*d) closed[c][e]+=s; }
            // apex (c,e): (c-i)^2+(e-w[i])^2=(c-n)^2+(e-y)^2, linear in c
            ll num=(ll)n*n-(ll)i*i+(ll)(e-y)*(e-y)-(ll)(e-w[i])*(e-w[i]); if(num%(2*u)==0){ ll c=num/(2*u); if(c>n&&c<H&&(ll)u*(e-w[i])!=(c-i)*d) closed[c][e]+=s; }
        }
    }
}
void rec(int n){
    nodes++;
    if(n>best){best=n;words=0;bw=w;} if(n==best)words++;
    for(int v=k-1;v>=0;v--){ if((n&&w[n-1]==v)||closed[n][v])continue; w.push_back(v); mark(n,1); rec(n+1); mark(n,-1); w.pop_back(); }
}
int main(int c,char**v){
    k=atoi(v[1]); closed.assign(H+400,vector<int>(k,0)); sq.assign(400*400,-1); for(int i=0;i<400;i++)sq[i*i]=i;
    rec(0); printf("k=%d L=%d words=%lld nodes=%lld:",k,best,words,nodes); for(int y:bw)printf(" %d",y); puts("");
}
