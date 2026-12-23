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

// Six rows, all n at once. A set with n+4 points = left end + runs and transitions + reversed right end.
// Ends: heads12.bin (prefixes up to the first clean column >= 12), transitions with change 0: exc.bin, other transitions: free search.
struct T{ int ch[64]; bool end; T(){ memset(ch,0,sizeof ch); end=false; } };
vector<T> hd, tr[6], tl[6][4]; int P0, MAXN = 1 << 30, mt; const int LC = 6; map<int,ll> ctl; ll symbolicFound;
int flip(int m){ int r=0; for(int i=0;i<K;i++) if(m>>i&1) r|=1<<(K-1-i); return r; }
void ins(vector<T>&t,const vector<int>&w){ int v=0; for(int m:w){ if(!t[v].ch[m]){ int id=t.size(); t[v].ch[m]=id; t.push_back(T()); } v=t[v].ch[m]; } t[v].end=true; }
vector<vector<int>> load(const char*f){ vector<vector<int>> R; vector<int> cur; FILE*in=fopen(f,"rb"); if(!in){ puts("missing file"); exit(1); } int ch; while((ch=fgetc(in))!=EOF){ if(ch) cur.push_back(ch-1); else { R.push_back(cur); cur.clear(); } } fclose(in); return R; }
int exs(const vector<int>&w){ int s=0; for(int m:w) s+=pc(m)-1; return s; }
// follows m,m,... from node v; the node where the word ends, or 0
int runEnd(vector<T>&t,int v,int m){ for(int i=0;i<40;i++){ v=t[v].ch[m]; if(!v) return 0; if(t[v].end) return v; } return 0; }
void out(const Aff& pos){ Snap s=snap(); bool ok=addClause({pos-cst(NMIN)}); if(ok){ st.wOK=false; ok=feasibleNow(); } if(ok){ found++; if(isConst(pos)) ctl[(int)pos.c]++; else symbolicFound++; if(found<=5||!isConst(pos)){ printf("FOUND n=%lld%s :",evalA(pos,st.w),isConst(pos)?"":"+"); for(auto&x:st.word) printf(" %s",x.c_str()); puts(""); } } restore(s); }
void tail(vector<T>&t,int v,Aff pos){ nodes++; if(t[v].end) out(pos); for(int q=0;q<64;q++) if(t[v].ch[q]){ Snap s=snap(); st.word.push_back(nm(q)); if(placeColumn(pos,q)) tail(t,t[v].ch[q],pos+cst(1)); restore(s); } }
void go(Aff pos,int r,int len,int P,int m);
template<class F> void sym(Aff pos,int y,F f){ for(int b=TH;b<=TH+1;b++){ Snap s=snap(); st.word.push_back(string(1,char('0'+y))+"^"+(b%2?"o":"e")); Aff nx; if(placeRun(pos,y,b,nx)) f(nx); restore(s); } }
void walk(vector<T>&t,int v,int prev,int len,Aff pos,int P,int m){ nodes++; if(t[v].end){ go(pos,__builtin_ctz(prev),len,P,m); return; }
  for(int q=0;q<64;q++) if(t[v].ch[q]){ 
    if(pc(q)==1&&q!=prev&&runEnd(t,v,q)) sym(pos,__builtin_ctz(q),[&](Aff nx){ go(nx,__builtin_ctz(q),1000,P,m); });
    Snap s=snap(); st.word.push_back(nm(q)); if(placeColumn(pos,q)) walk(t,t[v].ch[q],q,q==prev?len+1:1,pos+cst(1),P,m); restore(s); } }
void freeS(int r0,int prev,int len,Aff pos,int P,int m,int depth){ nodes++; if(depth>80){ puts("depth limit"); return; }
  for(int q=0;q<64;q++){ int np=P+pc(q)-1; if(np<-1||np>5||(depth==0&&q==(1<<r0))) continue; int l=q==prev?len+1:1;
    if(pc(q)==1&&q!=prev) sym(pos,__builtin_ctz(q),[&](Aff nx){ go(nx,__builtin_ctz(q),1000,np,m+1); });
    Snap s=snap(); st.word.push_back(nm(q)); if(placeColumn(pos,q)){ if(pc(q)==1&&l>=LC) go(pos+cst(1),__builtin_ctz(q),l,np,m+1); else freeS(r0,q,l,pos+cst(1),np,m,depth+1); } restore(s); } }
void go(Aff pos,int r,int len,int P,int m){ if(P<1||P>3) return; nodes++; if(m>mt) mt=m; int e=TGT-P; if(e>=1&&e<=P0) tail(tl[r][e],0,pos);
  if(P0==2) walk(tr[r],0,1<<r,len,pos,P,m+1); else freeS(r,1<<r,len,pos,P,m,0);
  if(len<TH-1){ Snap s=snap(); st.word.push_back(nm(1<<r)); if(placeColumn(pos,1<<r)) go(pos+cst(1),r,len+1,P,m); restore(s); } }
int main(int c,char**v){ setvbuf(stdout,NULL,_IONBF,0); K=6; E=25; TH=26; TGT=4; NMIN=atoi(v[1]);
  for(int r=0;r<6;r++){ tr[r].push_back(T()); for(int e=0;e<4;e++) tl[r][e].push_back(T()); }
  for(auto&e:load("exc.bin")) if(exs(e)==0&&e.size()>7){ int r=__builtin_ctz(e[0]); vector<int> t(e.begin()+6,e.end()); ins(tr[r],t); for(int&m:t) m=flip(m); ins(tr[5-r],t); 
    int q=__builtin_ctz(e.back()); vector<int> z(e.rbegin()+6,e.rend()); ins(tr[q],z); for(int&m:z) m=flip(m); ins(tr[5-q],z); }
  auto H=load("heads12.bin"); for(auto&h:H){ vector<int> t(h.rbegin()+6,h.rend()); ins(tl[__builtin_ctz(h.back())][exs(h)],t); }
  for(P0=2;P0<=3;P0++){ hd.assign(1,T()); int hn=0; for(auto&h:H) if(exs(h)==P0&&__builtin_ctz(h.back())<3){ hn++; ins(hd,h); }
    st=State(); st.w.assign(VM,0); st.rowCols.assign(K,{}); st.centers.assign(K,{}); modlog.clear(); nodes=found=unknownFM=symbolicFound=0; mt=0; ctl.clear(); MAXV=0;
    walk(hd,0,0,0,cst(0),P0,0);
    printf("P0=%d heads=%d nodes=%lld maxTransitionsTried=%d maxSymbolicRuns=%d unknown=%lld found=%lld withSymbolicRun=%lld;",P0,hn,nodes,mt,MAXV,unknownFM,found,symbolicFound); for(auto&p:ctl) printf(" n=%d:%lld",p.first,p.second); puts(""); } puts("DONE"); }
