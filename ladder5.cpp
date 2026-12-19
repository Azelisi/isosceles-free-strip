#include <bits/stdc++.h>
using namespace std;
int MAXN; vector<pair<int,int>> P; vector<int> colv; vector<long long> surv; map<int, string> ex;
bool iso(pair<int,int> a, pair<int,int> b, pair<int,int> c) {
    long long cr = (long long)(b.first - a.first) * (c.second - a.second) - (long long)(b.second - a.second) * (c.first - a.first);
    if (!cr) return false;
    auto d = [](pair<int,int> p, pair<int,int> q) { return (p.first - q.first) * (p.first - q.first) + (p.second - q.second) * (p.second - q.second); };
    int x = d(a, b), y = d(b, c), z = d(a, c); return x == y || y == z || x == z;
}
string draw() { string s; for (int y = 3; y >= 0; y--) { s += "  "; for (int c : colv) s += (c >> y & 1) ? 'X' : '.'; s += "\n"; } return s; }
long long complete = 0; map<int,long long> compN;
int MAXRUN = 5;
void dfs(int x, int lvl, int rr, int rl) {
    surv[x]++;
    if (ex.size() < 200 && !ex.count(x)) ex[x] = draw();
    if (x == MAXN) return;
    for (int c = 0; c < 16; c++) {
        int k = __builtin_popcount(c);
        if (c == 15) continue;
        int nl = lvl + k - 1;
        bool last = (nl >= 3);
        int nrr = 4, nrl = 0; if (k == 1) { int row = __builtin_ctz(c); nrr = row; nrl = (row == rr) ? rl + 1 : 1; if (nrl > MAXRUN) continue; }
        if (!last && (nl < 1 || nl > 2)) continue;
        size_t s = P.size(); bool ok = true;
        for (int y = 0; y < 4 && ok; y++) if (c >> y & 1) { pair<int,int> p{x, y}; for (size_t a = 0; a < P.size() && ok; a++) for (size_t b = a + 1; b < P.size(); b++) if (iso(P[a], P[b], p)) { ok = false; break; } P.push_back(p); }
        if (ok) { colv.push_back(c); if (last) { complete++; compN[x + 1]++; if (compN[x+1] <= 2) printf("complete ladder n=%d\n%s", x + 1, draw().c_str()); } else dfs(x + 1, nl, nrr, nrl); colv.pop_back(); }
        P.resize(s);
    }
}
int main(int argc, char** argv) { MAXN = atoi(argv[1]); surv.assign(MAXN + 1, 0); dfs(0, 0, 4, 0); for (int i = 1; i <= MAXN; i++) printf("prefix length %d: %lld\n", i, surv[i]); printf("complete ladders: %lld\n", complete); for (auto& e : compN) printf("  n=%d: %lld\n", e.first, e.second); }
