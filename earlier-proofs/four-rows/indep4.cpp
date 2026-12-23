#include <bits/stdc++.h>
using namespace std;
const int R = 4;

struct Strip {
    int W = 0;
    vector<uint8_t> col;
    vector<pair<int,int>> pts;
    void init(int w) { W = w; col.assign(w, 0); pts.clear(); }
    bool has(int x, int y) const { return x >= 0 && x < W && y >= 0 && y < R && (col[x] >> y & 1); }
    bool canAdd(int x, int y) const {
        vector<pair<long long,int>> ds;
        ds.reserve(pts.size());
        for (int i = 0; i < (int)pts.size(); i++) {
            long long dx = pts[i].first - x, dy = pts[i].second - y;
            ds.push_back({dx * dx + dy * dy, i});
        }
        sort(ds.begin(), ds.end());
        for (size_t i = 0; i < ds.size();) {
            size_t j = i;
            while (j < ds.size() && ds[j].first == ds[i].first) j++;
            if (j - i >= 3) return false;
            if (j - i == 2) {
                auto a = pts[ds[i].second], b = pts[ds[i + 1].second];
                if (a.first + b.first != 2 * x || a.second + b.second != 2 * y) return false;
            }
            i = j;
        }
        for (auto& q : pts) {
            long long dx = x - q.first, dy0 = y - q.second, d = dx * dx + dy0 * dy0;
            for (int ry = 0; ry < R; ry++) {
                long long dy = ry - q.second, rem = d - dy * dy;
                if (rem < 0) continue;
                long long s = llround(sqrtl((long double)rem));
                while (s * s > rem) s--;
                while ((s + 1) * (s + 1) <= rem) s++;
                if (s * s != rem) continue;
                for (int sg = -1; sg <= 1; sg += 2) {
                    if (s == 0 && sg == 1) continue;
                    long long rx = q.first + sg * s;
                    if (rx < 0 || rx >= W) continue;
                    if (!has((int)rx, ry)) continue;
                    if (rx == 2 * q.first - x && ry == 2 * q.second - y) continue;
                    return false;
                }
            }
        }
        return true;
    }
    bool addCol(int x, int mask) {
        size_t s = pts.size();
        for (int y = 0; y < R; y++) if (mask >> y & 1) {
            if (!canAdd(x, y)) { undoTo(s); return false; }
            pts.push_back({x, y}); col[x] |= 1 << y;
        }
        return true;
    }
    void undoTo(size_t s) { while (pts.size() > s) { auto p = pts.back(); pts.pop_back(); col[p.first] &= ~(1 << p.second); } }
};

bool isoFree(const vector<int>& cols) {
    Strip s; s.init(cols.size());
    for (int x = 0; x < (int)cols.size(); x++) if (!s.addCol(x, cols[x])) return false;
    return true;
}

int f(int m) { if (m == 0) return 0; if (m == 11) return 1; if (m >= 15 && (m & 1)) return 1; return 2; }
int pc(int m) { return __builtin_popcount(m); }

vector<int> word(vector<pair<int,int>> parts) { vector<int> w; for (auto [m, k] : parts) for (int i = 0; i < k; i++) w.push_back(m); return w; }
int B(int y) { return 1 << y; }
int B2(int a, int b) { return (1 << a) | (1 << b); }
int vflip(int m) { int r = 0; for (int y = 0; y < R; y++) if (m >> y & 1) r |= 1 << (R - 1 - y); return r; }
set<vector<int>> syms(const vector<int>& w) {
    set<vector<int>> out; vector<int> a = w, b = w; reverse(b.begin(), b.end());
    for (auto v : {a, b}) { out.insert(v); vector<int> u; for (int m : v) u.push_back(vflip(m)); out.insert(u); }
    return out;
}
set<vector<int>> families(int n) {
    set<vector<int>> F; vector<vector<int>> base;
    base.push_back(word({{B2(1, 2), 1}, {B(0), n - 2}, {B2(1, 2), 1}}));
    base.push_back(word({{B2(0, 3), 1}, {B(1), n - 2}, {B2(0, 3), 1}}));
    base.push_back(word({{B2(0, 1), 1}, {B(2), n - 2}, {B2(0, 1), 1}}));
    base.push_back(word({{B2(0, 1), 1}, {B(2), n - 2}, {B2(0, 3), 1}}));
    for (int b = 4; b <= 8; b++) { int a = n - 2 - b; if (a >= 4) base.push_back(word({{B2(0, 1), 1}, {B(2), a}, {B(3), b}, {B2(0, 1), 1}})); }
    for (int a = 3; a <= n - 5; a++) { int b = n - 2 - a; if (b >= 3) base.push_back(word({{B2(0, 3), 1}, {B(1), a}, {B(2), b}, {B2(0, 3), 1}})); }
    for (auto& w : base) for (auto& v : syms(w)) F.insert(v);
    return F;
}

// ---------- (1) ladders with runs <= 5 ----------
long long nodes; int maxLen; long long found;
Strip S;
void ladder(int c, int P, int rr, int rl) {
    nodes++; maxLen = max(maxLen, c);
    if (c >= 200) { puts("depth limit"); return; }
    for (int m = 0; m < 15; m++) {
        int np = P + pc(m) - 1, nr = -1, nl = 0;
        if (pc(m) == 1) { int y = __builtin_ctz(m); nr = y; nl = (y == rr) ? rl + 1 : 1; if (nl > 5) continue; }
        bool last = (np == 3 || np == 4), mid = (np == 1 || np == 2);
        if (!last && !mid) continue;
        size_t s = S.pts.size();
        if (!S.addCol(c, m)) continue;
        if (last) { found++; maxLen = max(maxLen, c + 1); }
        if (mid) ladder(c + 1, np, nr, nl);
        S.undoTo(s);
    }
}

// ---------- (2) odd n, runs <= 5 ----------
// columns 1-based: after placing column c, P = P(c); r = n - c exact (>=0) or -1 (>= 15)
void oddA(int c, int P, int r, int rr, int rl) {
    nodes++; maxLen = max(maxLen, c);
    if (r == 0) { if (P == 2) found++; return; }
    if (c >= 200) { puts("depth limit"); return; }
    int x = c + 1;
    for (int m = 0; m < 15; m++) {
        int np = P + pc(m) - 1, nr = -1, nl = 0;
        if (pc(m) == 1) { int y = __builtin_ctz(m); nr = y; nl = (y == rr) ? rl + 1 : 1; if (nl > 5) continue; }
        vector<int> opts;
        if (r < 0) { opts.push_back(-1); if (x % 2 == 1 && x >= 5) opts.push_back(14); } else opts.push_back(r - 1);
        vector<int> good;
        for (int o : opts) {
            if (o == 0) { if (np == 2) good.push_back(o); continue; }
            if (np > f(x)) continue;
            int lo = (o < 0) ? ((x % 2 == 0) ? 1 : 0) : 2 - f(o);
            if (np >= lo) good.push_back(o);
        }
        if (good.empty()) continue;
        size_t s = S.pts.size();
        if (!S.addCol(x - 1, m)) continue;
        for (int o : good) oddA(x, np, o, nr, nl);
        S.undoTo(s);
    }
}

// ---------- (4) attach ----------
long long attFound; int attDeep;
void attach(int c, int P, int r, int ell) {
    nodes++; attDeep = max(attDeep, c - ell - 1);
    if (r == 0) { if (P == 2) attFound++; return; }
    if (c - ell > 150) { puts("depth limit"); return; }
    int x = c + 1;
    for (int m = 0; m < 15; m++) {
        int np = P + pc(m) - 1;
        vector<int> opts;
        if (r < 0) { opts.push_back(-1); if (x % 2 == 0) opts.push_back(14); } else opts.push_back(r - 1);
        vector<int> good;
        for (int o : opts) {
            if (o >= 0 && x + o < 22) continue;
            if (o == 0) { if (np == 2) good.push_back(o); continue; }
            if (np > f(x)) continue;
            int lo = (o < 0) ? ((x % 2 == 1) ? 1 : 0) : 2 - f(o);
            if (np >= lo) good.push_back(o);
        }
        if (good.empty()) continue;
        size_t s = S.pts.size();
        if (!S.addCol(x - 1, m)) continue;
        for (int o : good) attach(x, np, o, ell);
        S.undoTo(s);
    }
}

// ---------- (5) leftend ----------
int K; long long nEnds, badEnds; vector<int> cur;
void leftend(int c, int P) {
    nodes++;
    if (c == K) {
        nEnds++;
        bool ok = (pc(cur[0]) == 2 || pc(cur[0]) == 3);
        int empt = 0;
        for (int x = 1; x < K; x++) { if (cur[x] == 0) empt++; else if (pc(cur[x]) != 1) ok = false; }
        if (empt > 1) ok = false;
        for (int y = 0; y < R; y++) {
            int first = -1, last = -1;
            for (int x = 0; x < K; x++) if (cur[x] >> y & 1) { if (first < 0) first = x; last = x; }
            for (int x = first; first >= 0 && x <= last; x++) if (cur[x] && !(cur[x] >> y & 1)) ok = false;
        }
        if (!ok) { badEnds++; if (badEnds <= 3) { for (int y = R - 1; y >= 0; y--) { for (int x = 0; x < K; x++) putchar(cur[x] >> y & 1 ? 'X' : '.'); puts(""); } puts(""); } }
        return;
    }
    int x = c + 1;
    for (int m = 0; m < 15; m++) {
        if (m == 0 && x > 14) continue;
        if (x >= 16 && pc(m) != 1) continue;
        int np = P + pc(m) - 1;
        if (np > f(x)) continue;
        if (np < ((x % 2 == 1) ? 1 : 0)) continue;
        size_t s = S.pts.size();
        if (!S.addCol(x - 1, m)) continue;
        cur.push_back(m); leftend(x, np); cur.pop_back();
        S.undoTo(s);
    }
}

// ---------- (6) single-point words ----------
int LMAX; vector<long long> wcnt, wbad;
bool stair(int lo, int hi) {
    for (int y = 0; y < R; y++) {
        int first = -1, last = -1;
        for (int x = lo; x < hi; x++) if (cur[x] == y) { if (first < 0) first = x; last = x; }
        for (int x = first; first >= 0 && x <= last; x++) if (cur[x] != y) return false;
    }
    return true;
}
void singw(int c) {
    wcnt[c]++;
    if (c >= 13 && !stair(2, c - 2)) wbad[c]++;
    if (c == LMAX) return;
    for (int y = 0; y < R; y++) {
        if (!S.canAdd(c, y)) continue;
        S.pts.push_back({c, y}); S.col[c] |= 1 << y; cur.push_back(y);
        singw(c + 1);
        cur.pop_back(); S.undoTo(S.pts.size() - 1);
    }
}

// ---------- (7) exact values ----------
vector<int> T; int bestCnt; long long cntAtLeast; int TARGET; int NN; vector<vector<int>> sols; bool collect;
void exact(int c, int cnt) {
    if (c == NN) {
        if (cnt > bestCnt) bestCnt = cnt;
        if (cnt >= TARGET) { cntAtLeast++; if (collect) sols.push_back(cur); }
        return;
    }
    for (int m = 15; m >= 0; m--) {
        int nc = cnt + pc(m);
        int need = collect ? TARGET : max(TARGET, bestCnt + 1);
        if (nc + T[NN - c - 1] < need) continue;
        size_t s = S.pts.size();
        if (!S.addCol(c, m)) continue;
        cur.push_back(m); exact(c + 1, nc); cur.pop_back();
        S.undoTo(s);
    }
}

int main(int argc, char** argv) {
    string mode = argv[1];
    if (mode == "ladder") {
        S.init(400); ladder(0, 0, -1, 0);
        printf("ladders, runs<=5: nodes=%lld, longest=%d, complete=%lld\n", nodes, maxLen, found);
    } else if (mode == "odd") {
        S.init(400); oddA(0, 0, -1, -1, 0);
        printf("odd n, runs<=5: nodes=%lld, longest=%d, complete with P(n)=2: %lld\n", nodes, maxLen, found);
    } else if (mode == "tworun") {
        int lo = atoi(argv[2]), hi = atoi(argv[3]);
        vector<int> H; for (int a = 0; a < R; a++) for (int b = a + 1; b < R; b++) H.push_back(B2(a, b));
        for (int n = lo; n <= hi; n += 2) {
            set<vector<int>> good;
            for (int h1 : H) for (int h2 : H) for (int r = 0; r < R; r++) for (int a = 1; a <= n - 2; a++) {
                int b = n - 2 - a;
                for (int s = 0; s < R; s++) {
                    if (b > 0 && s == r) continue;
                    if (b == 0 && s > 0) continue;
                    vector<int> w = word({{h1, 1}, {B(r), a}, {B(s), b}, {h2, 1}});
                    if (isoFree(w)) good.insert(w);
                }
            }
            auto F = families(n);
            printf("n=%d: isosceles-free H r^a s^b H words: %zu (2n+16=%d), families: %zu, equal: %s\n", n, good.size(), 2 * n + 16, F.size(), good == F ? "yes" : "NO");
        }
    } else if (mode == "attach") {
        int lmax = atoi(argv[2]);
        long long nX = 0, tot = 0; int deep = 0; long long totNodes = 0;
        for (int ell = 14; ell <= lmax; ell += 2) {
            for (auto& X : families(ell)) {
                nX++;
                S.init(ell + 1 + 200);
                for (int x = 0; x < ell; x++) if (!S.addCol(x, X[x])) { puts("family not isosceles-free!"); return 1; }
                nodes = 0; attFound = 0; attDeep = 0;
                int c0 = ell + 1;
                vector<int> rs = {-1}; for (int r = 1; r <= 14; r++) rs.push_back(r);
                for (int r : rs) { if (r >= 0 && ((c0 + r) % 2 || c0 + r < 22)) continue; attach(c0, 1, r, ell); }
                tot += attFound; deep = max(deep, attDeep); totNodes += nodes;
            }
        }
        printf("attach: X blocks=%lld (ell<=%d), complete=%lld, nodes=%lld, deepest Y=%d\n", nX, lmax, tot, totNodes, deep);
    } else if (mode == "leftend") {
        K = atoi(argv[2]); S.init(K + 2); leftend(0, 0);
        printf("leftend K=%d: nodes=%lld, prefixes=%lld, violating=%lld\n", K, nodes, nEnds, badEnds);
    } else if (mode == "singw") {
        LMAX = atoi(argv[2]); wcnt.assign(LMAX + 1, 0); wbad.assign(LMAX + 1, 0); S.init(LMAX + 1); singw(0);
        long long bad = 0; for (int c = 13; c <= LMAX; c++) bad += wbad[c];
        printf("single-point words up to %d: count at %d = %lld, non-staircase (13..%d, trim 2) = %lld\n", LMAX, LMAX, wcnt[LMAX], LMAX, bad);
    } else if (mode == "exact") {
        int nmax = atoi(argv[2]);
        T.assign(nmax + 1, 0);
        for (NN = 1; NN <= nmax; NN++) {
            S.init(NN); bestCnt = 0; TARGET = T[NN - 1]; collect = false; cntAtLeast = 0;
            exact(0, 0); T[NN] = bestCnt;
            string extra;
            if (NN % 2 == 0 && NN >= 14) {
                S.init(NN); TARGET = NN + 2; collect = true; sols.clear(); cntAtLeast = 0; exact(0, 0);
                set<vector<int>> got(sols.begin(), sols.end());
                extra = " #(n+2)=" + to_string(got.size()) + (got == families(NN) ? " = F1..F6" : " != F1..F6");
            }
            printf("n=%d T=%d%s\n", NN, T[NN], extra.c_str()); fflush(stdout);
        }
    }
}
