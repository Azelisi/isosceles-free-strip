#include <bits/stdc++.h>
#include <cassert>
using namespace std;
typedef long long ll;
typedef __int128 LL;
const int K = 5, NV = 8;
int gval(int m) { static const int t[22] = {0,4,3,3,3,3,3,3,4,3,4,3,3,2,3,2,2,3,2,3,2,3}; return m < 22 ? t[m] : 2; }
int popc(int m) { return __builtin_popcount(m); }
int T = 3, NMIN = 205;

struct Lin { ll c = 0; ll a[NV] = {}; };
Lin L(ll c) { Lin r; r.c = c; return r; }
Lin add(const Lin& x, const Lin& y) { Lin r; r.c = x.c + y.c; for (int i = 0; i < NV; i++) r.a[i] = x.a[i] + y.a[i]; return r; }
Lin sub(const Lin& x, const Lin& y) { Lin r; r.c = x.c - y.c; for (int i = 0; i < NV; i++) r.a[i] = x.a[i] - y.a[i]; return r; }
bool konst(const Lin& x) { for (int i = 0; i < NV; i++) if (x.a[i]) return false; return true; }
ll minVal(const Lin& x) { return x.c; }
Lin halfFloor(const Lin& x) { Lin r = x; for (int i = 0; i < NV; i++) { assert(x.a[i] % 2 == 0); r.a[i] = x.a[i] / 2; } r.c = (x.c >= 0) ? x.c / 2 : -((-x.c + 1) / 2); return r; }
Lin halfCeil(const Lin& x) { Lin y = x; y.c += 1; return halfFloor(y); }
bool parityEven(const Lin& x) { return ((x.c % 2) + 2) % 2 == 0; }
ll ev(const Lin& x, const vector<ll>& t) { ll s = x.c; for (int i = 0; i < NV; i++) s += x.a[i] * t[i]; return s; }

// literal: lin >= 0, tightened
int litKind(Lin& x) {
    ll gg = 0; for (int i = 0; i < NV; i++) gg = __gcd(gg, llabs(x.a[i]));
    if (gg == 0) return x.c >= 0 ? 1 : -1;
    if (gg > 1) { for (int i = 0; i < NV; i++) x.a[i] /= gg; x.c = (x.c >= 0) ? x.c / gg : -((-x.c + gg - 1) / gg); }
    bool allPos = true, allNeg = true; for (int i = 0; i < NV; i++) { if (x.a[i] < 0) allPos = false; if (x.a[i] > 0) allNeg = false; }
    if (allPos && x.c >= 0) return 1;
    if (allNeg && x.c < 0) return -1;
    return 0;
}

struct Q { LL n, d; };
LL gcd128(LL a, LL b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { LL t = a % b; a = b; b = t; } return a; }
Q mk(LL n, LL d = 1) { if (d < 0) { n = -n; d = -d; } LL g = gcd128(n, d); if (g > 1) { n /= g; d /= g; } return {n, d}; }
Q operator+(Q x, Q y) { return mk(x.n * y.d + y.n * x.d, x.d * y.d); }
Q operator-(Q x, Q y) { return mk(x.n * y.d - y.n * x.d, x.d * y.d); }
Q operator*(Q x, Q y) { return mk(x.n * y.n, x.d * y.d); }
Q operator/(Q x, Q y) { return mk(x.n * y.d, x.d * y.n); }
int sgn(Q x) { return x.n > 0 ? 1 : x.n < 0 ? -1 : 0; }
bool lessQ(Q x, Q y) { return x.n * y.d < y.n * x.d; }
long long lpCalls, unknowns;

bool lp(const vector<Lin>& cons, int nv, vector<Q>& sol) {
    lpCalls++;
    int m = cons.size(), ncol = nv + 2 * m;
    vector<vector<Q>> Tb(m, vector<Q>(ncol + 1, mk(0)));
    vector<int> basis(m);
    vector<bool> artRow(m, false);
    for (int i = 0; i < m; i++) {
        Q b = mk(-cons[i].c);
        for (int j = 0; j < nv; j++) Tb[i][j] = mk(cons[i].a[j]);
        Tb[i][nv + i] = mk(-1);
        if (sgn(b) < 0) { for (int j = 0; j < ncol; j++) Tb[i][j] = mk(0) - Tb[i][j]; b = mk(0) - b; basis[i] = nv + i; }
        else { Tb[i][nv + m + i] = mk(1); basis[i] = nv + m + i; artRow[i] = true; }
        Tb[i][ncol] = b;
    }
    vector<Q> o(ncol, mk(0)); Q W = mk(0);
    for (int i = 0; i < m; i++) if (artRow[i]) { W = W + Tb[i][ncol]; for (int j = 0; j < nv + m; j++) o[j] = o[j] - Tb[i][j]; }
    for (int iter = 0; iter < 2000; iter++) {
        if (sgn(W) == 0) break;
        int pc = -1;
        for (int j = 0; j < nv + m; j++) if (sgn(o[j]) < 0) { pc = j; break; }
        if (pc < 0) return false;
        int pr = -1; Q best = mk(0);
        for (int i = 0; i < m; i++) if (sgn(Tb[i][pc]) > 0) {
            Q r = Tb[i][ncol] / Tb[i][pc];
            if (pr < 0 || lessQ(r, best) || (!lessQ(best, r) && basis[i] < basis[pr])) { pr = i; best = r; }
        }
        if (pr < 0) { unknowns++; return true; }
        Q piv = Tb[pr][pc];
        for (int j = 0; j <= ncol; j++) Tb[pr][j] = Tb[pr][j] / piv;
        for (int i = 0; i < m; i++) if (i != pr && sgn(Tb[i][pc]) != 0) { Q f = Tb[i][pc]; for (int j = 0; j <= ncol; j++) Tb[i][j] = Tb[i][j] - f * Tb[pr][j]; }
        Q f = o[pc];
        for (int j = 0; j < ncol; j++) o[j] = o[j] - f * Tb[pr][j];
        W = W + f * Tb[pr][ncol];
        basis[pr] = pc;
    }
    if (sgn(W) != 0) { unknowns++; return true; }
    sol.assign(nv, mk(0));
    for (int i = 0; i < m; i++) if (basis[i] < nv) sol[basis[i]] = Tb[i][ncol];
    return true;
}

typedef vector<Lin> Clause;
struct Seg { int mask; bool sym; int var; Lin s, e; int id; };
struct St {
    vector<Seg> segs; vector<Clause> cl; vector<ll> wit; bool witOK = true; int nv = 0;
    vector<int> rc; vector<string> word;
} S;
long long nodes, found; int maxSegs, maxVars;
bool clauseSat(const Clause& c, const vector<ll>& t) { for (auto& l : c) if (ev(l, t) >= 0) return true; return false; }
bool clauseSatQ(const Clause& c, const vector<Q>& x, int nv) {
    for (auto& l : c) { Q s = mk(l.c); for (int i = 0; i < nv; i++) s = s + mk(l.a[i]) * x[i]; if (sgn(s) >= 0) return true; }
    return false;
}
long long budget;
bool tryInt(const vector<Q>& x, int nv) {
    for (int mask = 0; mask < (1 << nv); mask++) {
        vector<ll> t(NV, 0);
        for (int i = 0; i < nv; i++) { LL fl = x[i].n >= 0 ? x[i].n / x[i].d : -((-x[i].n + x[i].d - 1) / x[i].d); t[i] = (ll)fl + ((mask >> i & 1) ? 1 : 0); if (t[i] < 0) t[i] = 0; }
        bool ok = true; for (auto& c : S.cl) if (!clauseSat(c, t)) { ok = false; break; }
        if (ok) { S.wit = t; S.witOK = true; return true; }
    }
    return false;
}
// 1 feasible, 0 infeasible
int search(vector<Lin>& chosen) {
    if (--budget < 0) { unknowns++; return 1; }
    vector<Q> x;
    if (!lp(chosen, S.nv, x)) return 0;
    if (x.empty()) return 1;
    for (auto& c : S.cl) if (!clauseSatQ(c, x, S.nv)) {
        for (auto& l : c) { chosen.push_back(l); int r = search(chosen); chosen.pop_back(); if (r) return 1; }
        return 0;
    }
    tryInt(x, S.nv);
    return 1;
}
bool feasible() {
    if (S.witOK) { bool ok = true; for (auto& c : S.cl) if (!clauseSat(c, S.wit)) { ok = false; break; } if (ok) return true; }
    S.witOK = false;
    vector<Lin> chosen; budget = 5000;
    return search(chosen) == 1;
}
bool addCl(vector<Lin> lits) {
    Clause c;
    for (auto& l : lits) { int k = litKind(l); if (k == 1) return true; if (k == 0) c.push_back(l); }
    if (c.empty()) return false;
    S.cl.push_back(c); return true;
}

bool isoTri(int ax, int ay, int bx, int by, int cx, int cy) {
    ll cr = (ll)(bx - ax) * (cy - ay) - (ll)(by - ay) * (cx - ax); if (cr == 0) return false;
    ll p = (ll)(ax - bx) * (ax - bx) + (ll)(ay - by) * (ay - by), q = (ll)(bx - cx) * (bx - cx) + (ll)(by - cy) * (by - cy), r = (ll)(ax - cx) * (ax - cx) + (ll)(ay - cy) * (ay - cy);
    return p == q || q == r || p == r;
}
bool realize(int mask, int len) {
    for (int k = 0; k < len; k++) {
        int x = S.rc.size(); S.rc.push_back(0);
        for (int y = 0; y < K; y++) if (mask >> y & 1) {
            for (int x1 = max(0, x - 15); x1 <= x; x1++) for (int y1 = 0; y1 < K; y1++) if (S.rc[x1] >> y1 & 1)
                for (int x2 = x1; x2 <= x; x2++) for (int y2 = 0; y2 < K; y2++) if ((S.rc[x2] >> y2 & 1) && (x2 > x1 || y2 > y1))
                    if (isoTri(x1, y1, x2, y2, x, y)) return false;
            S.rc[x] |= 1 << y;
        }
    }
    return true;
}
bool hasPairAround(int mask, int y) { for (int v = 1; y - v >= 0 && y + v < K; v++) if ((mask >> (y - v) & 1) && (mask >> (y + v) & 1)) return true; return false; }
bool place(Seg sg, int realLen) {
    sg.id = S.segs.size();
    if (!realize(sg.mask, realLen)) return false;
    for (int y = 0; y < K; y++) {
        for (auto& o : S.segs) {
            if ((sg.mask >> y & 1) && !o.sym && popc(o.mask) >= 2 && hasPairAround(o.mask, y)) return false;
            if (!sg.sym && popc(sg.mask) >= 2 && hasPairAround(sg.mask, y) && (o.mask >> y & 1)) return false;
        }
    }
    size_t before = S.cl.size();
    for (int y = 0; y < K; y++) if (sg.mask >> y & 1) {
        bool aSingle = !sg.sym && konst(sub(sg.e, sg.s)) && sg.e.c == sg.s.c;
        for (auto& b : S.segs) if (b.mask >> y & 1) {
            bool bSingle = !b.sym && konst(sub(b.e, b.s)) && b.e.c == b.s.c;
            Lin lo = add(b.s, sg.s), hi = add(b.e, sg.e), p, q;
            if (aSingle && bSingle) { if (!parityEven(lo)) continue; p = halfFloor(lo); q = p; }
            else { p = halfCeil(lo); q = halfFloor(hi); }
            for (auto& c : S.segs) {
                if ((c.mask & ~(1 << y)) == 0) continue;
                if (!addCl({sub(sub(p, c.e), L(1)), sub(sub(c.s, q), L(1))})) return false;
            }
        }
    }
    S.segs.push_back(sg);
    maxSegs = max(maxSegs, (int)S.segs.size());
    if (S.cl.size() > before) return feasible();
    return true;
}
struct Save { size_t ns, ncl, nrc, nw; vector<ll> wit; bool witOK; int nv; };
Save save() { return {S.segs.size(), S.cl.size(), S.rc.size(), S.word.size(), S.wit, S.witOK, S.nv}; }
void load(const Save& s) { S.segs.resize(s.ns); S.cl.resize(s.ncl); S.rc.resize(s.nrc); S.word.resize(s.nw); S.wit = s.wit; S.witOK = s.witOK; S.nv = s.nv; }

// upper bound P <= g(c) at 1-based column c (c < n); may add equalities; returns false if impossible
bool upper(const Lin& c, int P, vector<vector<Lin>>& alts) {
    if (konst(c)) return P <= gval(c.c);
    if (P <= 2) return true;
    if (P >= 4) return false;
    for (int v : {14, 17, 19, 21}) if (v >= minVal(c)) alts.push_back({sub(c, L(v)), sub(L(v), c)});
    return !alts.empty();
}
string mname(int m) { string s; for (int y = 0; y < K; y++) if (m >> y & 1) s += char('0' + y); if (m == 0) return "_"; return popc(m) == 1 ? s : "{" + s + "}"; }

const int FAR = -1;
void dfs(Lin pos, int P, int R, int prevRun);
void afterColumn(Lin pos, int Pn, int R, int prevRun, int m) { dfs(add(pos, L(1)), Pn, R, prevRun); }

void report(int P) {
    found++;
    printf("FOUND P=%d t=", P); for (int i = 0; i < S.nv; i++) printf("%lld ", S.wit[i]); printf(": ");
    for (auto& w : S.word) printf("%s ", w.c_str()); puts("");
}

void dfs(Lin pos, int P, int R, int prevRun) {
    nodes++; maxVars = max(maxVars, S.nv);
    if (nodes % 500000 == 0) fprintf(stderr, "nodes=%lld segs=%zu nv=%d found=%lld lp=%lld unk=%lld\n", nodes, S.segs.size(), S.nv, found, lpCalls, unknowns);
    if (S.segs.size() > 300) { puts("segment limit"); return; }
    // columns with 0 or >= 2 points
    for (int m = 0; m < (1 << K); m++) {
        if (popc(m) == 1) continue;
        int Pn = P + popc(m) - 1;
        Lin c = add(pos, L(1));
        vector<int> rs; if (R == FAR) { rs.push_back(FAR); for (int r = 0; r <= 21; r++) rs.push_back(r); } else rs.push_back(R - 1);
        for (int r : rs) {
            if (r == 0) { if (Pn != T) continue; }
            else { int lo = (r == FAR) ? T - 2 : T - gval(r); if (Pn < lo) continue; }
            vector<vector<Lin>> alts;
            if (r != 0 && !upper(c, Pn, alts)) continue;
            if (alts.empty()) alts.push_back({});
            for (auto& eqs : alts) {
                Save sv = save();
                bool ok = true;
                for (auto& e : eqs) if (!addCl({e})) ok = false;
                if (ok && R == FAR && r != FAR) ok = addCl({sub(add(c, L(r)), L(NMIN))});
                Seg sg{m, false, -1, pos, pos, 0};
                S.word.push_back(mname(m));
                if (ok && place(sg, 1)) { if (r == 0) report(Pn); else dfs(add(pos, L(1)), Pn, r, -1); }
                load(sv);
            }
        }
    }
    // exact runs
    for (int y = 0; y < K; y++) {
        if (y == prevRun) continue;
        int kmax = (R == FAR) ? 15 : R;
        for (int k = 1; k <= kmax; k++) {
            vector<int> rs; if (R == FAR) { rs.push_back(FAR); for (int r = 0; r <= 21; r++) rs.push_back(r); } else rs.push_back(R - k);
            for (int r : rs) {
                bool ok = true; vector<vector<Lin>> altsAll;
                for (int j = 0; j < k && ok; j++) {
                    int rem = (r == FAR) ? FAR : r + (k - 1 - j);
                    if (rem == 0) { if (P != T) ok = false; continue; }
                    if (rem != FAR && rem >= 22) rem = FAR;
                    int lo = (rem == FAR) ? T - 2 : T - gval(rem); if (P < lo) { ok = false; break; }
                    vector<vector<Lin>> alts; Lin c = add(pos, L(j + 1));
                    if (!upper(c, P, alts)) { ok = false; break; }
                    if (!alts.empty()) { if (k > 1) { ok = false; break; } altsAll = alts; }
                }
                if (!ok) continue;
                if (altsAll.empty()) altsAll.push_back({});
                for (auto& eqs : altsAll) {
                    Save sv = save();
                    bool ok2 = true;
                    for (auto& e : eqs) if (!addCl({e})) ok2 = false;
                    Lin lastc = add(pos, L(k));
                    if (ok2 && R == FAR && r != FAR) ok2 = addCl({sub(add(lastc, L(r)), L(NMIN))});
                    Seg sg{1 << y, false, -1, pos, add(pos, L(k - 1)), 0};
                    S.word.push_back(string(1, char('0' + y)) + (k > 1 ? "^" + to_string(k) : ""));
                    if (ok2 && place(sg, k)) { if (r == 0) report(P); else dfs(add(pos, L(k)), P, r, y); }
                    load(sv);
                }
            }
        }
    }
    // symbolic runs (far only)
    if (R == FAR && P <= 2 && P >= max(0, T - 2)) {
        if (S.nv >= NV) { puts("var limit"); return; }
        for (int y = 0; y < K; y++) {
            if (y == prevRun) continue;
            for (int base = 16; base <= 17; base++) {
                for (int r = -1; r <= 21; r++) {
                    int r2 = (r == -1) ? FAR : r;
                    if (r2 == 0) { if (P != T) continue; }
                    else if (r2 != FAR) { bool bad = false; for (int d = r2; d <= 21; d++) if (P < T - gval(d)) bad = true; if (bad) continue; }
                    Save sv = save();
                    int v = S.nv++; S.wit[v] = 0;
                    Seg sg{1 << y, true, v, pos, add(pos, L(base - 1)), 0}; sg.e.a[v] = 2;
                    Lin next = add(sg.e, L(1));
                    bool ok = true;
                    if (r2 != FAR) ok = addCl({sub(add(sg.e, L(1 + r2)), L(NMIN))});
                    S.word.push_back(string(1, char('0' + y)) + "^" + (base % 2 ? "o" : "e"));
                    if (ok && place(sg, base)) {
                        if (r2 != FAR && !feasible()) { load(sv); continue; }
                        if (r2 == 0) report(P); else dfs(next, P, r2, y);
                    }
                    load(sv);
                }
            }
        }
    }
}
int main() {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (getenv("TGT")) T = atoi(getenv("TGT"));
    if (getenv("NMIN")) NMIN = atoi(getenv("NMIN"));
    S.wit.assign(NV, 0);
    dfs(L(0), 0, FAR, -1);
    printf("indep5 T=%d NMIN=%d: nodes=%lld found=%lld maxSegs=%d maxVars=%d lpCalls=%lld unknowns=%lld\n", T, NMIN, nodes, found, maxSegs, maxVars, lpCalls, unknowns);
}
