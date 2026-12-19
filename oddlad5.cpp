#include <bits/stdc++.h>
using namespace std;
int MAXC, MAXRUN = 5; vector<pair<int,int>> P; vector<int> colv; vector<long long> survF, survE; long long found = 0;
bool iso(pair<int,int> a, pair<int,int> b, pair<int,int> c) {
    long long cr = (long long)(b.first - a.first) * (c.second - a.second) - (long long)(b.second - a.second) * (c.first - a.first);
    if (!cr) return false;
    auto d = [](pair<int,int> p, pair<int,int> q) { return (p.first - q.first) * (p.first - q.first) + (p.second - q.second) * (p.second - q.second); };
    int x = d(a, b), y = d(b, c), z = d(a, c); return x == y || y == z || x == z;
}
int NPAR = getenv("NPAR") ? atoi(getenv("NPAR")) : 1;
int TGT = getenv("TGT") ? atoi(getenv("TGT")) : 2;
int f(int m) { if (m == 11) return 1; if (m >= 15 && (m & 1)) return 1; return 2; }
string draw() { string s; for (int y = 3; y >= 0; y--) { s += "  "; for (int c : colv) s += (c >> y & 1) ? 'X' : '.'; s += "\n"; } return s; }
// c = columns placed so far, lv = P(c); r = -1 far (n-c >= 15), else n - c exactly
void dfs(int c, int lv, int rr, int rl, int r) {
    if (r < 0) survF[c]++; else survE[c]++;
    if (r == 0) { if (lv == TGT) { found++; if (found <= 3) printf("counterexample n=%d\n%s", c, draw().c_str()); } return; }
    if (c >= MAXC) { printf("depth limit reached (far=%d)\n", r < 0); return; }
    for (int col = 0; col < 15; col++) {
        int k = __builtin_popcount(col), nl = lv + k - 1, nc = c + 1;
        int nrr = 4, nrl = 0; if (k == 1) { int row = __builtin_ctz(col); nrr = row; nrl = row == rr ? rl + 1 : 1; if (nrl > MAXRUN) continue; }
        vector<int> opts;
        if (r < 0) { opts.push_back(-1); if ((nc & 1) == NPAR && nc + 14 >= (NPAR ? 19 : 22)) opts.push_back(14); } else opts.push_back(r - 1);
        size_t s = P.size(); bool ok = true;
        for (int y = 0; y < 4 && ok; y++) if (col >> y & 1) { pair<int,int> p{c, y}; for (size_t a = 0; a < P.size() && ok; a++) for (size_t b = a + 1; b < P.size(); b++) if (iso(P[a], P[b], p)) { ok = false; break; } P.push_back(p); }
        if (ok) { colv.push_back(col);
            for (int nr : opts) {
                int hi = f(nc), lo;
                if (nr == 0) { if (nl != TGT) continue; dfs(nc, nl, nrr, nrl, 0); continue; }
                lo = nr < 0 ? max(0, TGT - (((nc ^ NPAR) & 1) ? 2 : 1)) : TGT - f(nr);
                if (nl < lo || nl > hi) continue;
                dfs(nc, nl, nrr, nrl, nr);
            }
            colv.pop_back(); }
        P.resize(s);
    }
}
int main(int argc, char** argv) { MAXC = atoi(argv[1]); survF.assign(MAXC + 2, 0); survE.assign(MAXC + 2, 0); dfs(0, 0, 4, 0, -1);
    for (int i = 1; i <= MAXC; i++) if (survF[i] || survE[i]) printf("length %d: far %lld exact %lld\n", i, survF[i], survE[i]); printf("counterexamples: %lld\n", found); }
