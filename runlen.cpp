#include <bits/stdc++.h>
using namespace std;
// longest isosceles-free word: one point per column, k rows, neighbouring columns in different rows
int k,a[4096],best=0; long long nodes=0; double tl; clock_t t0; bool stop=false; vector<int> bw;
bool ok(int n){
    for(int i=0;i<n;i++){ int u=n-i,d=a[n]-a[i],N=u*u+d*d;
        // apex n: |P_n-P_i|=|P_n-P_j|, j<i
        for(int j=max(0,n-u-k);j<i;j++){int U=n-j,e=a[n]-a[j]; if(U*U+e*e==N&&u*e!=U*d)return false;}
        // apex i, other point j<n on either side
        for(int e=0;e<k;e++){ int f=e-a[i],r=N-f*f; if(r<0)continue; int w=lround(sqrt((double)r)); if(w*w!=r)continue;
            for(int s=-1;s<2;s+=2){int j=i+s*w; if(j<0||j>=n||j==i||a[j]!=e)continue; if(u*f!=s*w*d)return false;} }
    }
    return true;
}
void rec(int n){
    if(stop)return; if((++nodes&4095)==0&&double(clock()-t0)/CLOCKS_PER_SEC>tl){stop=true;return;}
    if(n>best){best=n;bw.assign(a,a+n);} if(n>=4000){stop=true;return;}
    for(int v=0;v<k;v++){ if(n&&a[n-1]==v)continue; a[n]=v; if(ok(n))rec(n+1); if(stop)return; }
}
int main(int c,char**v){k=atoi(v[1]);tl=atof(v[2]);t0=clock();rec(0);
 printf("k=%d L=%d nodes=%lld t=%.0f %s:",k,best,nodes,double(clock()-t0)/CLOCKS_PER_SEC,stop?"STOPPED":"complete");for(int y:bw)printf(" %d",y);puts("");}
