#include <bits/stdc++.h>
using namespace std;

const int R = 4;
int W, PAT, RR, L, LPAR, D, SYM, C;

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (long long)(ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (long long)(bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (long long)(ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}
bool stairOK(int, int) { return true; }
bool okWith(vector<pair<int,int>> all, const vector<pair<int,int>>& nw) {
    for (auto& p : nw) {
        for (size_t a = 0; a < all.size(); a++)
            for (size_t b = a + 1; b < all.size(); b++)
                if (iso(all[a].first, all[a].second, all[b].first, all[b].second, p.first, p.second)) return false;
        all.push_back(p);
    }
    return true;
}
int units(int m) { int c = __builtin_popcount(m); return c ? c - 1 : 0; }
int colAt(uint64_t w, int i) { return w >> (4 * i) & 15; }

struct Side { int ph = 0, u = 0, nu = 0, cnt = 0, rr = 4, rl = 0, lm = 0, hm = 0, A = 15, B = 15, par = 0; };
int ftab[15] = {0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2};
int NPAR = getenv("NPAR") ? atoi(getenv("NPAR")) : 1, MINN = getenv("MINN") ? atoi(getenv("MINN")) : 21;
int TGT = getenv("TGT") ? atoi(getenv("TGT")) : 2;
int fc(int v, int p) { return v < 15 ? ftab[v] : (p ? 1 : 2); }
int CAPL = 99, CAPR = 99; int ENDLV = getenv("ENDLV") ? atoi(getenv("ENDLV")) : 3;
struct S {
    uint64_t Lw = 0, Rw = 0;
    int k = 0, st0 = 0, st1 = 0, lb = 0, rb = 0, yu = 0, yclosed = 0;
    Side l, r;
};
struct K { uint64_t a, b, c, d; bool operator==(const K& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; } };
struct KH { size_t operator()(const K& k) const { uint64_t h = k.a * 0x9E3779B97F4A7C15ULL ^ (k.b + 0x632BE59BD9B4E019ULL) * 0xC2B2AE3D27D4EB4FULL ^ (k.c ^ k.d << 40) * 0x165667B19E3779F9ULL; return h ^ h >> 29; } };
K enc(const S& s) {
    uint64_t c = (uint64_t)s.k | (uint64_t)s.st0 << 8 | (uint64_t)s.st1 << 10 | (uint64_t)s.lb << 12 | (uint64_t)s.rb << 20 | (uint64_t)s.yu << 28 | (uint64_t)s.yclosed << 30
        | (uint64_t)s.l.ph << 32 | (uint64_t)s.l.u << 36 | (uint64_t)s.l.nu << 38 | (uint64_t)s.l.cnt << 40
        | (uint64_t)s.r.ph << 44 | (uint64_t)s.r.u << 48 | (uint64_t)s.r.nu << 50 | (uint64_t)s.r.cnt << 52;
    return K{s.Lw, s.Rw, c, (uint64_t)(s.l.rr | s.l.rl << 3 | s.r.rr << 10 | s.r.rl << 13) | (uint64_t)s.l.lm << 20 | (uint64_t)s.l.hm << 24 | (uint64_t)s.r.lm << 28 | (uint64_t)s.r.hm << 32
        | (uint64_t)s.l.A << 40 | (uint64_t)s.l.B << 44 | (uint64_t)s.l.par << 48 | (uint64_t)s.r.A << 50 | (uint64_t)s.r.B << 54 | (uint64_t)s.r.par << 58};
}

// side program: returns false if the column is impossible; sets done when finished
// left: PAT 1: Y, gap 1, B- >=1 unit. PAT 2: Y, gap 2, B- >=2 units. PAT 3: Y, gap 1, B- 0 units, gap 1, B-- >= 2 units.
// right: Y, gap 1, B+ >= 1 unit.
bool stepSide(Side& s, int c, bool left, int& yu, int& yclosed, int g) {
    if (s.ph == 9) return c == 0 && g == 0;
    int k = __builtin_popcount(c), u = units(c);
    if (k == 1) { int row = __builtin_ctz(c); if (row == s.rr) s.rl++; else { s.rr = row; s.rl = 1; } if (s.rl > (left ? CAPL : CAPR)) { if (SYM) s.rl = (left ? CAPL : CAPR); else return false; } if (s.ph == 0 && s.rl >= 3) s.lm |= 1 << row; }
    else { s.rr = 4; s.rl = 0; }
    if (s.ph == 0) { if (c) { if (u) s.hm |= c; yu = min(yu + u, 3); } else { s.ph = 1; yclosed++; } }
    int nv = left ? s.nu - (k - 1) : s.nu + (k - 1);
    int np = s.par ^ 1, nA, nB;
    if (left) {
        if (s.A == 15) { if (g) { if (s.par != 1) return false; nA = 14; } else nA = 15; }
        else { if (g) return false; nA = s.A - 1; }
        nB = min(s.B + 1, 15);
    } else {
        if (s.B == 15) { if (g) { if ((NPAR ^ s.par) != 1) return false; nB = 14; } else nB = 15; }
        else { if (g) return false; nB = s.B - 1; }
        nA = min(s.A + 1, 15);
    }
    int lo = TGT - fc(nB, np ^ NPAR), hi = fc(nA, np);
    if (nv < lo || nv > hi) return false;
    s.nu = nv; s.A = nA; s.B = nB; s.par = np;
    if (left ? nA == 0 : nB == 0) { if (s.ph == 0) { s.ph = 1; yclosed++; } s.ph = 9; }
    return true;
}

int main(int argc, char** argv) {
    PAT = atoi(argv[1]); RR = atoi(argv[2]); L = atoi(argv[3]); W = atoi(argv[4]); D = atoi(argv[5]);
    int SHOW = argc > 6 ? atoi(argv[6]) : 0;
    SYM = L < 0; LPAR = SYM ? (-L) & 1 : L & 1;
    if (!SYM && !getenv("NOCAP")) { CAPL = L - 1; CAPR = L; }
    C = D;
    if (!SYM && C > W) { fprintf(stderr, "exact mode needs C <= W\n"); return 1; }
    unordered_set<K, KH> seen; unordered_map<K, pair<K, int>, KH> par;
    deque<S> q;
    int LE = SYM ? 40 + LPAR : L, ninit = 0;
    for (int pa = 0; pa < 2; pa++) for (int A0 = 0; A0 <= 15; A0++) for (int B1 = 0; B1 <= 15; B1++) for (int lam = 0; lam <= 2; lam++) {
        if (A0 < 15 && (A0 & 1) != pa) continue;
        int pb = (NPAR + pa + LE) & 1;
        if (B1 < 15 && (B1 & 1) != pb) continue;
        if (A0 < 15 && B1 < 15 && A0 + B1 + LE < MINN) continue;
        bool ok = true;
        for (int i = 0; i <= LE && ok; i++) {
            int a = A0 == 15 ? 15 : min(A0 + i, 15), b = B1 == 15 ? 15 : min(B1 + LE - i, 15), pc = (pa + i) & 1;
            if (lam > fc(a, pc) || lam < TGT - fc(b, pc ^ NPAR)) ok = false;
        }
        if (!ok) continue;
        S s0; s0.l.nu = s0.r.nu = lam;
        s0.l.A = A0; s0.l.B = B1 == 15 ? 15 : min(B1 + LE, 15); s0.l.par = pa;
        s0.r.A = A0 == 15 ? 15 : min(A0 + LE, 15); s0.r.B = B1; s0.r.par = (pa + LE) & 1;
        if (A0 == 0) { s0.l.ph = 9; s0.yclosed++; }
        if (B1 == 0) { s0.r.ph = 9; s0.yclosed++; }
        if (RR == 1) s0.st0 = 2;
        if (RR == 2) s0.st1 = 2;
        ninit++;
        if (seen.insert(enc(s0)).second) q.push_back(s0);
    }
    fprintf(stderr, "initial states %d\n", ninit);
    long long viol = 0, live = 0, shown = 0; int dmax = 0;
    vector<S> frontier;
    auto runCol = [&](int pos) { return (SYM || (pos >= 0 && pos < L)) ? (1 << RR) : 0; };
    while (!q.empty()) {
        S s = q.front(); q.pop_front();
        if (s.k == C) { frontier.push_back(s); continue; }
        int k = s.k + 1;
        dmax = max(dmax, k);
        for (int cl = 0; cl < 15; cl++) for (int cr = 0; cr < 15; cr++) for (int gl = 0; gl < 2; gl++) for (int gr = 0; gr < 2; gr++) {
            if (k == 1 && (cl == (1 << RR) || cr == (1 << RR))) continue;
            S t = s; t.k = min(k, C + 1);
            auto upd = [&](int& st, bool p, bool m) { if (st == 3 && (p || m)) return false; if (st == 1 && m) return false; if (st == 2 && p) return false; if (st == 0) st = p && m ? 3 : p ? 1 : m ? 2 : 0; return true; };
            bool bad = false;
            for (int c : {cl, cr}) {
                if (!upd(t.st0, (c & 1) && (c & 4), c & 2)) bad = true;
                if (!upd(t.st1, (c & 2) && (c & 8), c & 4)) bad = true;
            }
            if (bad) continue;
            if (!stepSide(t.l, cl, true, t.yu, t.yclosed, gl)) continue;
            if (!stepSide(t.r, cr, false, t.yu, t.yclosed, gr)) continue;
            if (!stairOK(t.l.lm | t.r.lm, t.l.hm | t.r.hm)) continue;
            vector<pair<int,int>> nl, nr;
            {
                vector<pair<int,int>> ol, orr;
                for (int i = 0; i < W; i++) {
                    int o = k - 1 - i;
                    int cL = o >= 1 ? colAt(s.Lw, i) : runCol(-o);
                    int cR = o >= 1 ? colAt(s.Rw, i) : runCol(L - 1 + o);
                    for (int y = 0; y < R; y++) { if (cL >> y & 1) ol.push_back({-o, y}); if (cR >> y & 1) orr.push_back({o, y}); }
                }
                for (int y = 0; y < R; y++) { if (cl >> y & 1) nl.push_back({-k, y}); if (cr >> y & 1) nr.push_back({k, y}); }
                if (!okWith(ol, nl) || !okWith(orr, nr)) continue;
            }
            if (k <= C && SYM) {
                int pj = ((k - LPAR + 1) % 2 + 2) % 2;
                for (int y = 0; y < R && !bad; y++) if ((cl >> y & 1) && y != RR) {
                    for (int y2 : {y}) if (y2 >= 0 && y2 < R && (s.rb >> (2 * y2 + pj) & 1)) bad = true;
                    t.lb |= 1 << (2 * y + (k & 1));
                }
                for (int y = 0; y < R && !bad; y++) if ((cr >> y & 1) && y != RR) {
                    for (int y2 : {y}) if (y2 >= 0 && y2 < R && (t.lb >> (2 * y2 + pj) & 1)) bad = true;
                    t.rb |= 1 << (2 * y + (k & 1));
                }
                if (bad) continue;
            } else if (k <= C) {
                vector<pair<int,int>> all, nl2, nr2;
                for (int x = 0; x < L; x++) all.push_back({x, RR});
                for (int i = 0; i < k - 1; i++) {
                    int o = k - 1 - i;
                    for (int y = 0; y < R; y++) {
                        if (colAt(s.Lw, i) >> y & 1) all.push_back({-o, y});
                        if (colAt(s.Rw, i) >> y & 1) all.push_back({L - 1 + o, y});
                    }
                }
                for (int y = 0; y < R; y++) { if (cl >> y & 1) nl2.push_back({-k, y}); if (cr >> y & 1) nr2.push_back({L - 1 + k, y}); }
                vector<pair<int,int>> nw = nl2; nw.insert(nw.end(), nr2.begin(), nr2.end());
                if (!okWith(all, nw)) continue;
            }
            uint64_t MSK = W >= 16 ? ~0ULL : (1ULL << (4 * W)) - 1;
            t.Lw = ((s.Lw << 4) | cl) & MSK; t.Rw = ((s.Rw << 4) | cr) & MSK;
            if (t.l.ph == 9 && t.r.ph == 9) {
                viol++;
                if (shown < SHOW) {
                    shown++;
                    vector<pair<int,int>> path{{cl, cr}}; K cur = enc(s);
                    while (par.count(cur)) { path.push_back({par[cur].second >> 4, par[cur].second & 15}); cur = par[cur].first; }
                    reverse(path.begin(), path.end());
                    int n = path.size();
                    printf("violation at depth %d:\n", n);
                    for (int y = R - 1; y >= 0; y--) {
                        printf("  ");
                        for (int i = n - 1; i >= 0; i--) putchar(path[i].first >> y & 1 ? 'X' : '.');
                        printf(y == RR ? "[run]" : "     ");
                        for (int i = 0; i < n; i++) putchar(path[i].second >> y & 1 ? 'X' : '.');
                        putchar('\n');
                    }
                }
                continue;
            }
            K e = enc(t);
            if (seen.insert(e).second) { q.push_back(t); if (SHOW) par[e] = {enc(s), cl << 4 | cr}; }
        }
    }

    // phase 2: each side alone, one-sided window, from the frontier
    struct N { uint64_t w; int ph, u, nu, cnt, st0, st1, rr, rl, lm, hm, A, B, par; bool operator==(const N& o) const { return w == o.w && ph == o.ph && u == o.u && nu == o.nu && cnt == o.cnt && st0 == o.st0 && st1 == o.st1 && rr == o.rr && rl == o.rl && lm == o.lm && hm == o.hm && A == o.A && B == o.B && par == o.par; } };
    struct NH { size_t operator()(const N& n) const { uint64_t h = n.w * 0x9E3779B97F4A7C15ULL ^ (uint64_t)(n.ph | n.u << 4 | n.nu << 8 | n.cnt << 12 | n.st0 << 16 | n.st1 << 18 | n.rr << 20 | n.rl << 23) * 0xC2B2AE3D27D4EB4FULL ^ (uint64_t)(n.lm | n.hm << 8 | n.A << 16 | n.B << 20 | n.par << 24) * 0x165667B19E3779F9ULL; return h ^ h >> 31; } };
    long long comb = 0, sideNodes = 0;
    for (int side = 0; side < 2; side++) {}
    unordered_map<N, int, NH> idL, idR;
    vector<vector<pair<int,int>>> adjL, adjR; vector<N> nodesL, nodesR;
    auto build = [&](bool left, unordered_map<N, int, NH>& id, vector<N>& nodes, vector<vector<pair<int,int>>>& adj, const vector<N>& starts) {
        deque<int> qq;
        auto get = [&](const N& n) { auto it = id.find(n); if (it != id.end()) return it->second; int i = nodes.size(); id[n] = i; nodes.push_back(n); adj.push_back({}); qq.push_back(i); return i; };
        for (auto& n : starts) get(n);
        while (!qq.empty()) {
            int i = qq.front(); qq.pop_front();
            N n = nodes[i];
            if (n.ph == 9) continue;
            vector<pair<int,int>> old;
            for (int j = 0; j < W; j++) for (int y = 0; y < R; y++) if (colAt(n.w, j) >> y & 1) old.push_back({-(j + 1), y});
            for (int c = 0; c < 15; c++) for (int g = 0; g < 2; g++) {
                N m = n;
                auto upd = [&](int& st, bool p, bool mm) { if (st == 3 && (p || mm)) return false; if (st == 1 && mm) return false; if (st == 2 && p) return false; if (st == 0) st = p && mm ? 3 : p ? 1 : mm ? 2 : 0; return true; };
                if (!upd(m.st0, (c & 1) && (c & 4), c & 2)) continue;
                if (!upd(m.st1, (c & 2) && (c & 8), c & 4)) continue;
                Side sd; sd.ph = n.ph; sd.u = n.u; sd.nu = n.nu; sd.cnt = n.cnt; sd.rr = n.rr; sd.rl = n.rl; sd.lm = n.lm; sd.hm = n.hm; sd.A = n.A; sd.B = n.B; sd.par = n.par;
                int yu = n.u, yc = 0, before = n.u;
                sd.u = 0; yu = 0;
                if (!stepSide(sd, c, left, yu, yc, g)) continue;
                int du = yu;
                if (!stairOK(sd.lm, sd.hm)) continue;
                vector<pair<int,int>> nw; for (int y = 0; y < R; y++) if (c >> y & 1) nw.push_back({0, y});
                if (!okWith(old, nw)) continue;
                uint64_t MSK = W >= 16 ? ~0ULL : (1ULL << (4 * W)) - 1;
                m.w = ((n.w << 4) | c) & MSK; m.rr = sd.rr; m.rl = sd.rl; m.ph = sd.ph; m.nu = sd.nu; m.cnt = sd.cnt; m.u = n.u + du; m.lm = sd.lm; m.hm = sd.hm; m.A = sd.A; m.B = sd.B; m.par = sd.par;
                (void)before;
                int j = get(m);
                adj[i].push_back({j, du});
            }
        }
    };
    vector<N> sL, sR;
    for (auto& f : frontier) {
        sL.push_back(N{f.Lw, f.l.ph, 0, f.l.nu, f.l.cnt, f.st0, f.st1, f.l.rr, f.l.rl, f.l.lm | f.r.lm, f.l.hm | f.r.hm, f.l.A, f.l.B, f.l.par});
        sR.push_back(N{f.Rw, f.r.ph, 0, f.r.nu, f.r.cnt, f.st0, f.st1, f.r.rr, f.r.rl, f.l.lm | f.r.lm, f.l.hm | f.r.hm, f.r.A, f.r.B, f.r.par});
    }
    build(true, idL, nodesL, adjL, sL);
    build(false, idR, nodesR, adjR, sR);
    auto fix = [&](vector<N>& nodes, vector<vector<pair<int,int>>>& adj) {
        vector<int> can(nodes.size(), 0);
        for (size_t i = 0; i < nodes.size(); i++) if (nodes[i].ph == 9) can[i] = 1;
        bool ch = true;
        while (ch) { ch = false;
            for (size_t i = 0; i < nodes.size(); i++) { int c = can[i]; for (auto& e : adj[i]) c |= can[e.first]; if (c != can[i]) { can[i] = c; ch = true; } } }
        return can;
    };
    vector<int> canL = fix(nodesL, adjL), canR = fix(nodesR, adjR);
    sideNodes = nodesL.size() + nodesR.size();
    for (size_t f = 0; f < frontier.size(); f++) {
        int a = canL[idL[sL[f]]], b = canR[idR[sR[f]]];
        for (int x = 0; x < 1; x++) for (int y = 0; y < 1; y++) if (a && b) {
            comb++;
            if (comb <= SHOW) {
                const S& s = frontier[f];
                vector<pair<int,int>> path; K cur = enc(s);
                while (par.count(cur)) { path.push_back({par[cur].second >> 4, par[cur].second & 15}); cur = par[cur].first; }
                reverse(path.begin(), path.end());
                int n = path.size();
                printf("open frontier (Y units so far %d, left ph %d, right ph %d, extra units L%d R%d):\n", s.yu, s.l.ph, s.r.ph, x, y);
                for (int yy = R - 1; yy >= 0; yy--) {
                    printf("  ");
                    for (int i = n - 1; i >= 0; i--) putchar(path[i].first >> yy & 1 ? 'X' : '.');
                    printf(yy == RR ? "[run]" : "     ");
                    for (int i = 0; i < n; i++) putchar(path[i].second >> yy & 1 ? 'X' : '.');
                    putchar('\n');
                }
            }
            goto nextf; }
        nextf:;
    }
    printf("PAT=%d run row %d L=%s%d W=%d C=%d: joint states=%zu, violations inside radius C=%lld, frontier=%zu, side nodes=%lld, frontier states that can still fail=%lld\n", PAT, RR, SYM ? "big, parity " : "", SYM ? LPAR : L, W, C, seen.size(), viol, frontier.size(), sideNodes, comb);
}
