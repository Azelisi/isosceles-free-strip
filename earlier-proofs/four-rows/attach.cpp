// Step 1 of the extremal-set proof: no extremal set (even n >= 22) is an (F1)-(F6) block X of length l >= 14,
// an empty column, and a tail Y. Usage: attach <maxl>; SIG=1 uses only the signature of X.
#include <bits/stdc++.h>
using namespace std;
typedef pair<int,int> P2;
bool iso(P2 a, P2 b, P2 c) {
    long long cr = (long long)(b.first - a.first) * (c.second - a.second) - (long long)(b.second - a.second) * (c.first - a.first);
    if (!cr) return false;
    auto d = [](P2 p, P2 q) { return (p.first - q.first) * (p.first - q.first) + (p.second - q.second) * (p.second - q.second); };
    int x = d(a, b), y = d(b, c), z = d(a, c); return x == y || y == z || x == z;
}
int f(int m) { if (m == 0) return 0; if (m == 11) return 1; if (m >= 15 && (m & 1)) return 1; return 2; }
vector<P2> pts; long long nodes, found, beyond; int maxDepth, ELL, SIGM, PRES, VP; bool KT[40][4];
bool addCol(int c, int col) {
    size_t s = pts.size();
    for (int y = 0; y < 4; y++) if (col >> y & 1) {
        P2 p{c, y};
        if (SIGM) { int d = c - ELL; if (d > 16) { beyond++; pts.resize(s); return false; }
            if (KT[d][y] || (VP >> y & 1)) { pts.resize(s); return false; }
            if (y <= 1 && (col >> y & 1) && (col >> (y + 2) & 1) && (PRES >> (y + 1) & 1)) { pts.resize(s); return false; } }
        for (size_t a = 0; a < pts.size(); a++) for (size_t b = a + 1; b < pts.size(); b++) if (iso(pts[a], pts[b], p)) { pts.resize(s); return false; }
        pts.push_back(p);
    }
    return true;
}
// c = last placed column, lv = P(c), r = n - c (-1: >= 15)
void dfs(int c, int lv, int r) {
    nodes++; maxDepth = max(maxDepth, c - ELL - 1);
    if (r == 0) { if (lv == 2) found++; return; }
    if (c - ELL > 200) { printf("depth limit\n"); return; }
    for (int col = 0; col < 15; col++) {
        int k = __builtin_popcount(col), nl = lv + k - 1, nc = c + 1;
        vector<int> opts;
        if (r < 0) { opts.push_back(-1); if (!(nc & 1)) opts.push_back(14); } else opts.push_back(r - 1);
        bool any = false;
        for (int nr : opts) { if (nr >= 0 && nc + nr < 22) continue; int lo = nr < 0 ? ((nc & 1) ? 1 : 0) : 2 - f(nr); if (nl >= lo && nl <= f(nc)) any = true; }
        if (!any) continue;
        size_t s = pts.size();
        if (!addCol(nc, col)) continue;
        for (int nr : opts) { if (nr >= 0 && nc + nr < 22) continue; int lo = nr < 0 ? ((nc & 1) ? 1 : 0) : 2 - f(nr); if (nl >= lo && nl <= f(nc)) dfs(nc, nl, nr); }
        pts.resize(s);
    }
}
// run one X (columns 1..ell); returns found
long long runX(const vector<int>& X) {
    ELL = X.size(); pts.clear(); nodes = 0; found = 0; maxDepth = 0;
    SIGM = getenv("SIG") != nullptr; int W = SIGM ? 20 : 1000;
    if (SIGM) { PRES = VP = 0; for (int i = 0; i < ELL - 20; i++) { PRES |= X[i]; if ((X[i] & 5) == 5) VP |= 2; if ((X[i] & 10) == 10) VP |= 4; }
        for (int d = 0; d < 40; d++) for (int y = 0; y < 4; y++) { KT[d][y] = false; int x2 = ELL + d; if (d < 2 || d > 16) continue;
            for (int x1 = 1; x1 <= ELL - 20; x1++) if ((X[x1 - 1] >> y & 1) && (x1 + x2) % 2 == 0) { int m = (x1 + x2) / 2; if (m <= ELL && (X[m - 1] & ~(1 << y))) KT[d][y] = true; } } }
    for (int i = max(0, ELL - W); i < ELL; i++) for (int y = 0; y < 4; y++) if (X[i] >> y & 1) pts.push_back({i + 1, y});
    int c = ELL + 1, lv = 1;
    vector<int> opts{-1}; for (int r0 = 1; r0 <= 14; r0++) if (((c + r0) & 1) == 0 && c + r0 >= 22) opts.push_back(r0);
    for (int r0 : opts) { int lo = r0 < 0 ? ((c & 1) ? 1 : 0) : 2 - f(r0); if (lv >= lo && lv <= f(c)) dfs(c, lv, r0); }
    return found;
}
string show(const vector<int>& X) { string s; for (int y = 3; y >= 0; y--) { for (int c : X) s += (c >> y & 1) ? 'X' : '.'; s += '/'; } return s; }
vector<int> refl(vector<int> X) { for (int& c : X) { int d = 0; for (int y = 0; y < 4; y++) if (c >> y & 1) d |= 1 << (3 - y); c = d; } return X; }
int main(int argc, char** argv) {
    int LMAX = atoi(argv[1]);
    vector<vector<int>> Xs;
    auto run = [](int r, int a) { return vector<int>(a, 1 << r); };
    auto cat = [](vector<vector<int>> parts) { vector<int> v; for (auto& p : parts) v.insert(v.end(), p.begin(), p.end()); return v; };
    for (int l = 14; l <= LMAX; l += 2) {
        int m = l - 2;
        vector<vector<int>> base = { cat({{6}, run(0, m), {6}}), cat({{9}, run(1, m), {9}}), cat({{3}, run(2, m), {3}}), cat({{3}, run(2, m), {9}}) };
        for (int b = 4; b <= 8; b++) if (m - b >= 4) base.push_back(cat({{3}, run(2, m - b), run(3, b), {3}}));
        for (int a = 3; a <= m - 3; a++) base.push_back(cat({{9}, run(1, a), run(2, m - a), {9}}));
        for (auto& X : base) { auto R = X; reverse(R.begin(), R.end()); for (auto& V : {X, R, refl(X), refl(R)}) Xs.push_back(V); }
    }
    long long tot = 0, totNodes = 0; int worst = 0; string worstX;
    for (auto& X : Xs) { long long fd = runX(X); tot += fd; totNodes += nodes; if (maxDepth > worst) { worst = maxDepth; worstX = show(X); } if (fd) printf("FOUND with X=%s\n", show(X).c_str()); }
    printf("beyond offset 16: %lld; X sets=%zu, complete sets found=%lld, nodes=%lld, deepest Y=%d (X=%s)\n", beyond, Xs.size(), tot, totNodes, worst, worstX.c_str());
}
