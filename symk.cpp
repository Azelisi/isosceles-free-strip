#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
const int VM = 8; int K = 5, TH = 16, E = 15, TAIL = 22, DSW = 21, NPAR = -1, gE = 2, gO = 2;
vector<int> gtab;
int pc(int m) { return __builtin_popcount(m); }
int g(int m) { if (m < TAIL) return gtab[m]; return (m % 2) ? gO : gE; }
int TGT = 3, NMIN = 205, MAXV = 0; ll nodes, found, unknownFM, fmCalls; int maxDepth;

struct Aff { ll c = 0; ll k[VM] = {}; };
Aff operator+(const Aff& a, const Aff& b) { Aff r; r.c = a.c + b.c; for (int i = 0; i < VM; i++) r.k[i] = a.k[i] + b.k[i]; return r; }
Aff operator-(const Aff& a, const Aff& b) { Aff r; r.c = a.c - b.c; for (int i = 0; i < VM; i++) r.k[i] = a.k[i] - b.k[i]; return r; }
Aff cst(ll c) { Aff r; r.c = c; return r; }
bool isConst(const Aff& a) { for (int i = 0; i < VM; i++) if (a.k[i]) return false; return true; }
Aff half(const Aff& a, int rnd) { Aff r = a; ll c = a.c; if (((c % 2) + 2) % 2) c += rnd; r.c = c / 2; if (c < 0 && c % 2) r.c = (c - 1) / 2; for (int i = 0; i < VM; i++) r.k[i] = a.k[i] / 2; return r; }
ll evalA(const Aff& a, const vector<ll>& w) { ll s = a.c; for (int i = 0; i < VM; i++) s += a.k[i] * w[i]; return s; }

typedef vector<Aff> Clause;
int litState(const Aff& l) { bool pos = true, neg = true; for (int i = 0; i < VM; i++) { if (l.k[i] < 0) pos = false; if (l.k[i] > 0) neg = false; } if (pos && l.c >= 0) return 1; if (neg && l.c < 0) return -1; return 0; }

bool fmFeasible(const vector<Aff>& rowsIn, int nv) {
    fmCalls++;
    vector<array<ll, VM + 1>> rows;
    for (auto& a : rowsIn) { array<ll, VM + 1> r; for (int i = 0; i < VM; i++) r[i] = a.k[i]; r[VM] = a.c; rows.push_back(r); }
    for (int i = 0; i < nv; i++) { array<ll, VM + 1> r{}; r[i] = 1; rows.push_back(r); }
    auto norm = [&](array<ll, VM + 1>& r) { ll gg = 0; for (int i = 0; i < VM; i++) gg = __gcd(gg, llabs(r[i])); if (gg > 1) { for (int i = 0; i < VM; i++) r[i] /= gg; ll c = r[VM]; r[VM] = (c >= 0) ? c / gg : -((-c + gg - 1) / gg); } };
    for (auto& r : rows) norm(r);
    for (int j = 0; j < nv; j++) {
        vector<array<ll, VM + 1>> P, N, Z;
        for (auto& r : rows) (r[j] > 0 ? P : r[j] < 0 ? N : Z).push_back(r);
        if ((ll)P.size() * N.size() + Z.size() > 4000) { unknownFM++; return true; }
        for (auto& p : P) for (auto& n : N) { array<ll, VM + 1> r; for (int i = 0; i <= VM; i++) r[i] = p[i] * (-n[j]) + n[i] * p[j]; norm(r); Z.push_back(r); }
        sort(Z.begin(), Z.end()); Z.erase(unique(Z.begin(), Z.end()), Z.end());
        rows = Z;
    }
    for (auto& r : rows) if (r[VM] < 0) return false;
    return true;
}
ll dpllBudget;
bool dpll(vector<Aff>& units, const vector<Clause>& cl, size_t i, int nv) {
    if (--dpllBudget < 0) { unknownFM++; return true; }
    if (!fmFeasible(units, nv)) return false;
    if (i == cl.size()) return true;
    for (auto& l : cl[i]) { units.push_back(l); bool ok = dpll(units, cl, i + 1, nv); units.pop_back(); if (ok) return true; }
    return false;
}

struct Atom { int row; Aff s, e; bool single; int colId; };
struct State {
    vector<Atom> atoms; vector<Clause> clauses; vector<ll> w; bool wOK = true; int nv = 0;
    vector<int> rcol;
    vector<vector<int>> rowCols, centers;
    vector<string> word;
} st;

bool satisfiedBy(const Clause& c, const vector<ll>& w) { for (auto& l : c) if (evalA(l, w) >= 0) return true; return false; }
bool findWitness() {
    auto ok = [&](const vector<ll>& w) { for (auto& c : st.clauses) if (!satisfiedBy(c, w)) return false; return true; };
    if (ok(st.w)) return true;
    static const ll steps[] = {1,2,3,4,5,6,8,10,12,16,20,24,32,48,64,96,128,192,256,512,1024,2048,4096,8192,16384,65536};
    vector<ll> w = st.w;
    for (int round = 0; round < 4; round++) {
        for (int i = 0; i < st.nv; i++) for (ll d : steps) { vector<ll> u = w; u[i] += d; if (ok(u)) { st.w = u; return true; } }
        int bi = -1; ll bd = 0; size_t best = 0;
        for (int i = 0; i < st.nv; i++) for (ll d : steps) { vector<ll> u = w; u[i] += d; size_t sc = 0; for (auto& c : st.clauses) sc += satisfiedBy(c, u); if (sc > best) { best = sc; bi = i; bd = d; } }
        if (bi < 0) break;
        w[bi] += bd;
    }
    return false;
}
bool feasibleNow() {
    if (st.wOK) { bool all = true; for (auto& c : st.clauses) if (!satisfiedBy(c, st.w)) { all = false; break; } if (all) return true; }
    if (findWitness()) { st.wOK = true; return true; }
    st.wOK = false;
    vector<Aff> units; vector<Clause> rest;
    for (auto& c : st.clauses) { if (c.size() == 1) units.push_back(c[0]); else rest.push_back(c); }
    dpllBudget = 20000;
    bool res = dpll(units, rest, 0, st.nv);
    static int dbg = 0;
    if (getenv("DBG") && res && dbg++ < 3) { fprintf(stderr, "no witness but feasible; nv=%d word:", st.nv); for (auto& w : st.word) fprintf(stderr, " %s", w.c_str()); fprintf(stderr, "\n"); for (auto& c : st.clauses) { for (auto& l : c) { fprintf(stderr, "  [%lld", l.c); for (int i = 0; i < st.nv; i++) fprintf(stderr, " %+lld*t%d", l.k[i], i); fprintf(stderr, " >=0]"); } fprintf(stderr, "\n"); } }
    return res;
}
bool newClause = false;
bool addClause(Clause c) {
    Clause r;
    for (auto& l : c) { int s = litState(l); if (s == 1) return true; if (s == 0) r.push_back(l); }
    if (r.empty()) return false;
    st.clauses.push_back(r); newClause = true; return true;
}

bool isoR(int ax, int ay, int bx, int by, int cx, int cy) {
    ll cr = (ll)(bx - ax) * (cy - ay) - (ll)(by - ay) * (cx - ax); if (!cr) return false;
    auto d = [](int x1, int y1, int x2, int y2) { return (ll)(x1 - x2) * (x1 - x2) + (ll)(y1 - y2) * (y1 - y2); };
    ll p = d(ax, ay, bx, by), q = d(bx, by, cx, cy), r = d(ax, ay, cx, cy); return p == q || q == r || p == r;
}
bool localOK(int rx, int y) {
    vector<pair<int,int>> pts;
    for (int x = max(0, rx - E); x <= rx; x++) for (int yy = 0; yy < K; yy++) if (st.rcol[x] >> yy & 1) pts.push_back({x, yy});
    for (size_t i = 0; i < pts.size(); i++) for (size_t j = i + 1; j < pts.size(); j++) if (isoR(pts[i].first, pts[i].second, pts[j].first, pts[j].second, rx, y)) return false;
    return true;
}
bool alphaClauses(const Atom& A) {
    for (auto& B : st.atoms) {
        if (B.row != A.row) continue;
        Aff ss = B.s + A.s, ee = B.e + A.e;
        Aff p, q;
        if (B.single && A.single) { if (((ss.c % 2) + 2) % 2) continue; p = half(ss, 0); q = p; }
        else { p = half(ss, 1); q = half(ee, -1); }
        bool pqc = isConst(p) && isConst(q);
        for (auto& C : st.atoms) {
            if (C.row == A.row) continue;
            if (pqc && isConst(C.s) && isConst(C.e)) { if (p.c <= C.e.c && C.s.c <= q.c) return false; continue; }
            Clause cl; cl.push_back(p - C.e - cst(1)); cl.push_back(C.s - q - cst(1));
            if (!addClause(cl)) return false;
        }
    }
    return true;
}
bool betaOK() {
    for (int y = 0; y < K; y++) for (int x : st.centers[y]) for (int c : st.rowCols[y]) if (c != x) return false;
    return true;
}
int colCounter = 0;

vector<pair<int, Atom>> modlog;
struct Snap { size_t ml; size_t na, nc, nr; vector<ll> w; bool wOK; int nv; vector<size_t> rc, ce; size_t nw; };
Snap snap() { Snap s{modlog.size(), st.atoms.size(), st.clauses.size(), st.rcol.size(), st.w, st.wOK, st.nv, {}, {}, st.word.size()}; for (int y = 0; y < K; y++) { s.rc.push_back(st.rowCols[y].size()); s.ce.push_back(st.centers[y].size()); } return s; }
void restore(const Snap& s) { while (modlog.size() > s.ml) { auto& pr = modlog.back(); if (pr.first < (int)st.atoms.size()) st.atoms[pr.first] = pr.second; modlog.pop_back(); } st.atoms.resize(s.na); st.clauses.resize(s.nc); st.rcol.resize(s.nr); st.w = s.w; st.wOK = s.wOK; st.nv = s.nv; for (int y = 0; y < K; y++) { st.rowCols[y].resize(s.rc[y]); st.centers[y].resize(s.ce[y]); } st.word.resize(s.nw); }

bool placeColumn(const Aff& pos, int mask) {
    int id = colCounter++;
    int rx = st.rcol.size(); st.rcol.push_back(0);
    newClause = false;
    int mergeIdx = -1;
    if (pc(mask) == 1 && rx > 0 && st.rcol[rx - 1] == mask && isConst(pos)) {
        int y = __builtin_ctz(mask);
        for (int i = (int)st.atoms.size() - 1; i >= 0; i--) if (st.atoms[i].row == y) { if (isConst(st.atoms[i].e) && st.atoms[i].e.c == pos.c - 1) mergeIdx = i; break; }
    }
    for (int y = 0; y < K; y++) if (mask >> y & 1) {
        if (!localOK(rx, y)) return false;
        st.rcol[rx] |= 1 << y;
        Atom A{y, pos, pos, true, id};
        if (!alphaClauses(A)) return false;
        if (mergeIdx >= 0) { modlog.push_back({mergeIdx, st.atoms[mergeIdx]}); st.atoms[mergeIdx].e = pos; st.atoms[mergeIdx].single = false; id = st.atoms[mergeIdx].colId; }
        else st.atoms.push_back(A);
    }
    for (int y = 0; y < K; y++) {
        for (int v = 1; y - v >= 0 && y + v < K; v++) if ((mask >> (y - v) & 1) && (mask >> (y + v) & 1)) st.centers[y].push_back(id);
        if (mask >> y & 1) st.rowCols[y].push_back(id);
    }
    if (!betaOK()) return false;
    return newClause ? feasibleNow() : true;
}
bool placeRun(const Aff& pos, int y, int base, Aff& endNext) {
    if (st.nv >= VM) { puts("var limit"); return false; }
    int v = st.nv++; MAXV = max(MAXV, st.nv); st.w[v] = 0; newClause = false;
    int id = colCounter++;
    for (int i = 0; i < base; i++) {
        int rx = st.rcol.size(); st.rcol.push_back(0);
        if (!localOK(rx, y)) return false;
        st.rcol[rx] |= 1 << y;
    }
    Atom A{y, pos, pos + cst(base - 1), false, id}; A.e.k[v] += 2;
    if (!alphaClauses(A)) return false;
    st.atoms.push_back(A);
    st.rowCols[y].push_back(id);
    if (newClause && !feasibleNow()) return false;
    if (!betaOK()) return false;
    endNext = A.e + cst(1);
    return true;
}

string nm(int m) { string s; for (int y = 0; y < K; y++) if (m >> y & 1) s += char('0' + y); return pc(m) == 1 ? s : "{" + s + "}"; }

// pos = next column position (0-based x), P = excess after previous columns, d = remaining columns incl. next? we use d = n - (number placed), -1 far

int par(const Aff& a) { return (int)(((a.c % 2) + 2) % 2); }
ll cminOf(const Aff& a) { return a.c; }
// upper bound P <= g(c), c = 1-based column (Aff). Returns alternatives: each a list of literals (>= 0) to add; empty outer = impossible
vector<vector<Aff>> upperAlts(const Aff& c, int P) {
    vector<vector<Aff>> out;
    if (isConst(c)) { if (P <= g(c.c)) out.push_back({}); return out; }
    int pc_ = par(c); ll cm = cminOf(c);
    bool allOK = true;
    for (ll v = cm; v < TAIL + 2; v++) if (((v % 2) + 2) % 2 == pc_ && g(v) < P) allOK = false;
    if (allOK) { out.push_back({}); return out; }
    for (ll v = cm; v < TAIL; v++) if (((v % 2) + 2) % 2 == pc_ && g(v) >= P) out.push_back({c - cst(v), cst(v) - c});
    if (((pc_ ? gO : gE)) >= P) out.push_back({c - cst(TAIL)});
    return out;
}
int farLow(const Aff& c) {
    if (NPAR < 0) return TGT - max(gE, gO);
    int pd = ((NPAR - par(c)) % 2 + 2) % 2;
    return TGT - (pd ? gO : gE);
}
void report(int P) {
    found++;
    if (found <= 20 || getenv("PRINTALL")) { printf("FOUND P=%d w=", P); for (int i = 0; i < st.nv; i++) printf("%lld ", st.w[i]); printf(" : "); for (auto& s : st.word) printf("%s ", s.c_str()); puts(""); }
}
vector<string> guide; bool guided = false;
// Splitting: a job "p1 ... pm | s" is the node reached by child indices p1..pm with its children >= s.
// When BUDGET nodes are spent, the unexplored rest is written out as new jobs.
vector<int> path, jobPath; int jobStart = 0; ll budget = -1; bool aborted = false; FILE* restF = nullptr;
int curChild = 0; bool estMode = false, estCount = false; int estPick = 0; double estW = 1, estSum = 0; int estDepth = 0; mt19937_64 rng(1);
void emitJob(int start) { for (int x : path) fprintf(restF, "%d ", x); fprintf(restF, "| %d\n", start); }
void body(Aff pos, int P, int d, int runRow, int runLen, int symRow, bool exactPos, int depth);
void dfs(Aff pos, int P, int d, int runRow, int runLen, int symRow, bool exactPos, int depth) {
    int me = curChild++;
    if (estMode) {
        if (depth > 0 && (estCount || me != estPick)) return;
        int sv = curChild; estSum += estW; estDepth = max(estDepth, depth);
        if (d == 0) { if (P >= TGT) report(P); curChild = sv; return; }
        estCount = true; curChild = 0; body(pos, P, d, runRow, runLen, symRow, exactPos, depth);
        int c = curChild; estCount = false;
        if (c) { estPick = rng() % c; double w = estW; estW *= c; curChild = 0; body(pos, P, d, runRow, runLen, symRow, exactPos, depth); estW = w; }
        estPick = -1; curChild = sv; return;
    }
    if (depth > 0) {
        if (aborted) return;
        size_t lev = depth - 1;
        if (lev < jobPath.size()) { if (me != jobPath[lev]) return; }
        else if (lev == jobPath.size() && me < jobStart) return;
        path.push_back(me);
    }
    int sv = curChild;
    bool inside = (size_t)depth > jobPath.size() || ((size_t)depth == jobPath.size() && jobStart == 0);
    if (inside && budget == 0) { emitJob(0); aborted = true; }
    else {
        if (inside && budget > 0) budget--;
        if (inside) { nodes++; maxDepth = max(maxDepth, depth); }
        curChild = 0; body(pos, P, d, runRow, runLen, symRow, exactPos, depth);
    }
    curChild = sv;
    if (depth > 0) {
        path.pop_back();
        if (aborted && (size_t)(depth - 1) >= jobPath.size()) emitJob(me + 1);
    }
}
void body(Aff pos, int P, int d, int runRow, int runLen, int symRow, bool exactPos, int depth) {
    if (guided) { size_t L = st.word.size(); if (L > guide.size() || (L > 0 && st.word[L - 1] != guide[L - 1])) return; if (d == 0 && L != guide.size()) return; }
    if (restF == nullptr && !estMode && nodes % 200000 == 0) fprintf(stderr, "nodes=%lld depth=%d maxDepth=%d nv=%d clauses=%zu found=%lld fm=%lld unk=%lld\n", nodes, depth, maxDepth, st.nv, st.clauses.size(), found, fmCalls, unknownFM);
    if (depth > 400) { puts("depth limit"); return; }
    if (d == 0) { if (P >= TGT) report(P); return; }
    auto symB = [&]() {
    if (d < 0 && P >= TGT - min(gE, gO) && P >= 0 && P <= min(gE, gO)) {
        for (int y = 0; y < K; y++) {
            if (runRow == y || symRow == y) continue;
            for (int base = TH; base <= TH + 1; base++) {
                Snap s = snap();
                st.word.push_back(string(1, char('0' + y)) + "^" + (base % 2 ? "o" : "e"));
                Aff nxt;
                if (placeRun(pos, y, base, nxt)) {
                    dfs(nxt, P, -1, -1, 0, y, false, depth + 1);
                    Snap s2 = snap();
                    bool ok2 = addClause({nxt + cst(DSW - NMIN)}) && feasibleNow();
                    if (NPAR >= 0 && (par(nxt) + DSW) % 2 != NPAR) ok2 = false;
                    if (ok2) dfs(nxt, P, DSW, y, 1000, -1, false, depth + 1);
                    restore(s2);
                }
                restore(s);
            }
        }
    }
    };
    static bool sf = getenv("SYMFIRST") != nullptr;
    if (sf) symB();
    Aff c = pos + cst(1);
    for (int m = 0; m < (1 << K); m++) {
        int k = pc(m), np = P + k - 1;
        int nr = -1, nl = 0;
        if (k == 1) { int y = __builtin_ctz(m); if (d < 0 && symRow == y) continue; nr = y; nl = (y == runRow) ? runLen + 1 : 1; if (d < 0 && nl >= TH) continue; }
        vector<int> ds; if (d < 0) { ds.push_back(-1); ds.push_back(DSW); } else ds.push_back(d - 1);
        for (int nd : ds) {
            if (nd == 0) { if (NPAR >= 0 && par(c) != NPAR) continue; }
            else {
                int lo = nd < 0 ? farLow(c) : TGT - g(nd);
                if (np < lo) continue;
            }
            if (nd == DSW && d < 0 && NPAR >= 0 && (par(c) + DSW) % 2 != NPAR) continue;
            vector<vector<Aff>> alts = (nd == 0) ? vector<vector<Aff>>{{}} : upperAlts(c, np);
            for (auto& lits : alts) {
                Snap s = snap();
                bool ok = true;
                for (auto& l : lits) if (!addClause({l})) ok = false;
                if (ok && nd == DSW && d < 0) ok = addClause({c + cst(DSW - NMIN)});
                st.word.push_back(nm(m));
                if (ok && placeColumn(pos, m)) dfs(pos + cst(1), np, nd, nr, nl, -1, exactPos, depth + 1);
                restore(s);
            }
        }
    }
    if (!sf) symB();
}

bool fullCheck(const vector<int>& cols) {
    vector<pair<int,int>> p; for (int x = 0; x < (int)cols.size(); x++) for (int y = 0; y < K; y++) if (cols[x] >> y & 1) p.push_back({x, y});
    for (size_t a = 0; a < p.size(); a++) for (size_t b = a + 1; b < p.size(); b++) for (size_t c = b + 1; c < p.size(); c++)
        if (isoR(p[a].first, p[a].second, p[b].first, p[b].second, p[c].first, p[c].second)) return false;
    return true;
}
void runTest(string wordStr) {
    st = State(); st.w.assign(VM, 0); st.rowCols.assign(K, {}); st.centers.assign(K, {}); modlog.clear();
    stringstream ss(wordStr); string tok; Aff pos = cst(0); bool ok = true;
    vector<pair<int,int>> blocks;
    while (ss >> tok && ok) {
        if (tok == "_") { ok = placeColumn(pos, 0); pos = pos + cst(1); blocks.push_back({0, 1}); continue; }
        if (tok[0] == '{') { int m = 0; for (char ch : tok) if (isdigit(ch)) m |= 1 << (ch - '0'); ok = placeColumn(pos, m); pos = pos + cst(1); blocks.push_back({m, 1}); continue; }
        int y = tok[0] - '0';
        if (tok.size() == 1) { ok = placeColumn(pos, 1 << y); pos = pos + cst(1); blocks.push_back({1 << y, 1}); continue; }
        string r = tok.substr(2);
        if (r == "e" || r == "o") { Aff nx; int base = r == "e" ? TH : TH + 1; ok = placeRun(pos, y, base, nx); pos = nx; blocks.push_back({1 << y, -(1000 * base + st.nv)}); }
        else { int L = stoi(r); for (int i = 0; i < L && ok; i++) { ok = placeColumn(pos, 1 << y); pos = pos + cst(1); } blocks.push_back({1 << y, L}); }
    }
    if (ok && getenv("NMINW")) ok = addClause({pos - cst(atoi(getenv("NMINW")))});
    if (ok) { st.wOK = false; ok = feasibleNow(); }
    printf("%-45s : %s", wordStr.c_str(), ok ? "feasible" : "INFEASIBLE");
    if (ok && st.wOK) {
        vector<int> cols; for (auto [m, L] : blocks) { ll len = L; if (L < 0) { int base = (-L) / 1000, v = (-L) % 1000 - 1; len = base + 2 * st.w[v]; } for (ll i = 0; i < len; i++) cols.push_back(m); }
        printf("  witness t=("); for (int i = 0; i < st.nv; i++) printf("%lld%s", st.w[i], i + 1 < st.nv ? "," : ""); printf(") n=%zu full check: %s", cols.size(), fullCheck(cols) ? "isosceles-free" : "NOT FREE");
    }
    puts("");
}
int main(int argc, char** argv) {
    setvbuf(stdout, NULL, _IONBF, 0);
    if (getenv("TGT")) TGT = atoi(getenv("TGT"));
    if (getenv("K")) K = atoi(getenv("K"));
    if (getenv("GUIDE")) { guided = true; stringstream ss(getenv("GUIDE")); string t; while (ss >> t) { size_t p = t.find('^'); if (p != string::npos && isdigit(t[p + 1])) { int k = atoi(t.c_str() + p + 1); for (int i = 0; i < k; i++) guide.push_back(t.substr(0, p)); } else guide.push_back(t == "_" ? string("{}") : t); } }
    if (getenv("NPAR")) NPAR = atoi(getenv("NPAR"));
    if (K == 5) { gtab = {0,4,3,3,3,3,3,3,4,3,4,3,3,2,3,2,2,3,2,3,2,3}; TAIL = 22; gE = gO = 2; E = 15; }
    else if (K == 6) { gtab = {0,5,4,5,4,4,4,4,4,3,4,5,5,4,4,3,4,5,4,3,4,3,3,3,4,3,4,3,3,3,3,3,3,3,4}; TAIL = 35; gE = gO = 3; E = 25; }
    else if (K == 3) { gtab = {0,2,2,1,1}; TAIL = 5; gE = 2; gO = 1; E = 3; }
    else if (K == 4) { gtab = {0,3,2,2,2,2,2,2,2,2,2,1,2,2,2}; TAIL = 15; gE = 2; gO = 1; E = 9; }
    TH = E + 1; DSW = TAIL - 1;
    for (int m = 1; m <= TAIL + 1; m++) if (g(m) < min(gE, gO)) { puts("g below tail min"); return 1; }
    if (getenv("NMIN")) NMIN = atoi(getenv("NMIN"));
    if (getenv("WORDS")) { ifstream in(getenv("WORDS")); string line; while (getline(in, line)) if (!line.empty()) runTest(line); return 0; }
    st.w.assign(VM, 0); st.rowCols.assign(K, {}); st.centers.assign(K, {});
    if (getenv("EST")) {
        estMode = true; int N = atoi(getenv("EST")); rng.seed(getenv("SEED") ? atoi(getenv("SEED")) : 1); double tot = 0, sq = 0, mx = 0; int md = 0;
        for (int i = 0; i < N; i++) { estSum = 0; estW = 1; estPick = 0; curChild = 0; estDepth = 0; dfs(cst(0), 0, -1, -1, 0, -1, true, 0); tot += estSum; sq += estSum * estSum; mx = max(mx, estSum); md = max(md, estDepth); }
        double m = tot / N; printf("EST probes=%d mean=%.4g stderr=%.3g max=%.4g maxDepth=%d found=%lld\n", N, m, sqrt((sq / N - m * m) / N), mx, md, found); return 0; }
    if (getenv("JOBS")) {
        ifstream in(getenv("JOBS")); restF = fopen(getenv("REST"), "wb"); budget = getenv("BUDGET") ? atoll(getenv("BUDGET")) : -1; string line;
        while (getline(in, line)) {
            if (budget == 0) { fprintf(restF, "%s\n", line.c_str()); continue; }
            jobPath.clear(); path.clear(); aborted = false; stringstream ss(line); string t; while (ss >> t && t != "|") jobPath.push_back(stoi(t)); ss >> jobStart;
            curChild = 0; dfs(cst(0), 0, -1, -1, 0, -1, true, 0);
        }
        fclose(restF);
    } else dfs(cst(0), 0, -1, -1, 0, -1, true, 0);
    printf("TGT=%d NMIN=%d: nodes=%lld found=%lld maxDepth=%d maxVars=%d fmCalls=%lld unknownFM=%lld\n", TGT, NMIN, nodes, found, maxDepth, MAXV, fmCalls, unknownFM);
}
