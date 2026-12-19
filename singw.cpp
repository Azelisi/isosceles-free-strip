#include <bits/stdc++.h>
using namespace std;
int N, BB; vector<int> w; int bestMid = 0; vector<int> bestMW; vector<long long> cnt; vector<long long> nonstair; int bestNS = 0; vector<int> bestW;
bool iso(int a, int ya, int b, int yb, int c, int yc) {
    long long cr = (long long)(b - a) * (yc - ya) - (long long)(yb - ya) * (c - a);
    if (!cr) return false;
    auto d = [](int x1, int y1, int x2, int y2) { return (x1 - x2) * (x1 - x2) + (y1 - y2) * (y1 - y2); };
    int p = d(a, ya, b, yb), q = d(b, yb, c, yc), r = d(a, ya, c, yc); return p == q || q == r || p == r;
}
bool stair(const vector<int>& v) { int seen = 0, last = -1; for (int y : v) { if (y != last) { if (seen >> y & 1) return false; seen |= 1 << y; last = y; } } return true; }
void dfs() {
    int c = w.size();
    cnt[c]++; if (c > 2 * BB) { vector<int> mid(w.begin() + BB, w.end() - BB); if (!stair(mid) && c > bestMid) { bestMid = c; bestMW = w; } } if (!stair(w)) { nonstair[c]++; if (c > bestNS) { bestNS = c; bestW = w; } }
    if (c == N) return;
    for (int y = 0; y < 4; y++) {
        bool ok = true;
        for (int i = 0; i < c && ok; i++) for (int j = i + 1; j < c && ok; j++) if (iso(i, w[i], j, w[j], c, y)) ok = false;
        if (ok) { w.push_back(y); dfs(); w.pop_back(); }
    }
}
int main(int argc, char** argv) { N = atoi(argv[1]); BB = atoi(argv[2]); cnt.assign(N + 1, 0); nonstair.assign(N + 1, 0); dfs();
    for (int i = 10; i <= N; i += 5) printf("len %d: words %lld, not staircases %lld\n", i, cnt[i], nonstair[i]);
    printf("longest non-staircase: %d: ", bestNS); for (int y : bestW) printf("%d", y); printf("\n"); printf("B=%d: longest word with non-staircase middle: %d: ", BB, bestMid); for (int y : bestMW) printf("%d", y); printf("\n"); }
