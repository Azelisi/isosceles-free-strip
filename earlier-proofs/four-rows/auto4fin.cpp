#include <bits/stdc++.h>
using namespace std;

const int R = 4;
int W, C;
uint64_t LOW;
typedef unsigned __int128 u128; struct H { size_t operator()(u128 x) const { return std::hash<uint64_t>()((uint64_t)x ^ (uint64_t)(x >> 64) * 0x9E3779B97F4A7C15ULL); } };

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

bool localOK(uint64_t s, int c) {
    vector<pair<int, int>> A;
    for (int i = 0; i < W; i++)
        for (int y = 0; y < R; y++)
            if ((s >> (R * i + y)) & 1) A.push_back({i, y});
    int k = A.size();
    for (int y = 0; y < R; y++) if (c >> y & 1) A.push_back({W, y});
    int m = A.size();
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++)
            for (int d = max(b + 1, k); d < m; d++)
                if (iso(A[a].first, A[a].second, A[b].first, A[b].second, A[d].first, A[d].second)) return false;
    return true;
}

bool pairUpd(int st, bool p, bool m, int& ns) {
    if (st == 3 && (p || m)) return false;
    if (st == 1 && m) return false;
    if (st == 2 && p) return false;
    ns = st == 0 ? (p && m ? 3 : p ? 1 : m ? 2 : 0) : st;
    return true;
}

int tUp(int k) {
    if (k == 1) return 3;
    if (k <= 10) return 2;
    if (k == 11) return 1;
    if (k <= 13) return 2;
    return k % 2 ? 1 : 2;
}
int tLow(int k) { return k % 2 ? 0 : 1; }

const int KCAP = 16;
int posOf(int kk) { return kk; }

int main(int argc, char** argv) {
    W = atoi(argv[1]);
    C = atoi(argv[2]);
    LOW = R * W == 64 ? ~0ULL : (1ULL << (R * W)) - 1;
    auto pack = [&](uint64_t win, int kk, int E, int s0, int s1, int j) {
        return (u128)win | ((u128)(kk | ((E + 1) << 5) | (s0 << 8) | (s1 << 10) | (j << 12)) << 64);
    };
    auto tval = [](int r) { return r == 1 ? 3 : r <= 10 ? 2 : r == 11 ? 1 : 2; };
    vector<u128> id2s;
    unordered_map<u128, int, H> s2id;
    vector<vector<pair<int, int>>> adj; vector<pair<int,int>> par;
    auto getId = [&](u128 s) {
        auto it = s2id.find(s);
        if (it != s2id.end()) return it->second;
        int id = id2s.size();
        s2id[s] = id; id2s.push_back(s); adj.emplace_back(); par.push_back({-1, 0});
        return id;
    };
    getId(pack(0, 0, 0, 0, 0, 31));
    for (size_t i = 0; i < id2s.size(); i++) {
        u128 s = id2s[i];
        uint64_t win = (uint64_t)s; uint32_t meta = (uint32_t)(s >> 64);
        int kk = meta & 31, E = (int)(meta >> 5 & 7) - 1, st0 = meta >> 8 & 3, st1 = meta >> 10 & 3, jj = meta >> 12 & 31;
        if (jj == 0) continue;
        int pos = kk < KCAP ? kk + 1 : KCAP + ((kk - KCAP + 1) & 1);
        int realPosParity = pos & 1;
        for (int c = 0; c < 16; c++) {
            int e = E + __builtin_popcount(c) - 1;
            int up = pos < KCAP ? tUp(pos) : (realPosParity ? 1 : 2);
            if (jj == 1) up = 2;
            if (e > up) continue;
            vector<int> nj;
            if (jj == 31) { if (e >= (realPosParity ? 0 : 1)) nj.push_back(31); if (e >= 2 - tval(14)) nj.push_back(14); }
            else { int r = jj - 1; if (r == 0 ? e == 2 : e >= 2 - tval(r)) nj.push_back(r); }
            if (nj.empty()) continue;
            int n0, n1;
            if (!pairUpd(st0, (c & 1) && (c & 4), c & 2, n0)) continue;
            if (!pairUpd(st1, (c & 2) && (c & 8), c & 4, n1)) continue;
            if (!localOK(win, c)) continue;
            uint64_t nwin = (R * W == 64 ? (win >> R) : (win >> R)) | ((uint64_t)c << (R * (W - 1)));
            int nk = pos;
            if (pos > KCAP) nk = KCAP + ((pos - KCAP) & 1);
            for (int j2 : nj) {
                if (pos >= 11 && (j2 == 31 || j2 >= 10) && __builtin_popcount(c) != 1) continue;
                size_t before = id2s.size(); int t = getId(pack(nwin, nk, e, n0, n1, j2)); if (id2s.size() > before) par[t] = {(int)i, c};
                adj[i].push_back({t, c});
            }
        }
    }
    int NS = id2s.size();
    printf("W=%d states=%d\n", W, NS);
    auto colsRead = [&](int s) { return (int)(id2s[s] >> 64) & 31; };
    auto jOf = [&](int s) { return (int)(id2s[s] >> 76) & 31; };
    int D = C, QMAX = 8;
    struct K { uint64_t a, b, c, d; bool operator==(const K& o) const { return a == o.a && b == o.b && c == o.c && d == o.d; } };
    struct KH { size_t operator()(const K& k) const { return k.a * 0x9E3779B97F4A7C15ULL ^ (k.b + 0x632BE59BD9B4E019ULL) * 0xBF58476D1CE4E5B9ULL ^ k.c * 0x94D049BB133111EBULL ^ (k.d + 0x2545F4914F6CDD1DULL) * 0xD6E8FEB86659FD93ULL; } };
    struct PS_ { int a, b, c1, ph; uint64_t head, qu; };
    unordered_map<K, int, KH> pid;
    vector<PS_> pst;
    vector<vector<pair<int, char>>> padj;
    vector<array<int, 4>> ppar; vector<vector<array<int, 3>>> plab;
    auto getP = [&](const PS_& x, array<int, 4> pr) {
        K key{((uint64_t)x.a << 32) | (uint64_t)x.b, ((uint64_t)x.c1 << 8) | (uint64_t)x.ph, x.head, x.qu};
        auto it = pid.find(key);
        if (it != pid.end()) return it->second;
        int id = pst.size();
        pid[key] = id; pst.push_back(x); padj.emplace_back(); plab.emplace_back(); ppar.push_back(pr);
        return id;
    };
    for (auto [t, c] : adj[0]) getP({t, t, c, 0, (uint64_t)c, 0}, {-1, c, c, -1});
    long long edges = 0, overflows = 0; int maxq = 0;
    for (size_t i = 0; i < pst.size(); i++) {
        PS_ cur = pst[i]; maxq = max(maxq, (int)(cur.qu & 15));
        if (jOf(cur.b) == 0) continue;
        int a = cur.a, b = cur.b, c1 = cur.c1, ph = cur.ph;
        int pb = colsRead(b), qa = colsRead(a) + 1;
        bool restrictA = true;
        for (auto [b1, cB1] : adj[b])
            for (auto [b2, cB2] : adj[b1]) {
                uint64_t nh = cur.head;
                if (pb + 1 <= 10) nh |= (uint64_t)cB1 << (4 * pb);
                if (pb + 2 <= 10) nh |= (uint64_t)cB2 << (4 * (pb + 1));
                uint64_t qu = cur.qu;
                int qlen = qu & 15, qidx = qu >> 4 & 15;
                auto rowAt = [&](uint64_t q, int j) { return (int)(q >> (8 + 6 * j) & 3); };
                auto longAt = [&](uint64_t q, int j) { return (int)(q >> (10 + 6 * j) & 1); };
                auto waitAt = [&](uint64_t q, int j) { return (int)(q >> (11 + 6 * j) & 7); };
                bool reject = false, over = false, stop = false;
                auto bApp = [&](int pos, int c) {
                    if (ph != 0 || stop) return;
                    if (pos >= 11 && __builtin_popcount(c) != 1) { stop = true; return; }
                    if (pos < 11) return;
                    int r = __builtin_ctz(c);
                    if (qlen > 0 && rowAt(qu, qlen - 1) == r) {
                        if (!longAt(qu, qlen - 1)) {
                            for (int j = 0; j < qlen - 1; j++) if (rowAt(qu, j) == r) reject = true;
                            qu |= 1ULL << (10 + 6 * (qlen - 1));
                        }
                        return;
                    }
                    int last = -1;
                    for (int j = 0; j < qlen; j++) if (rowAt(qu, j) == r) last = j;
                    if (last >= 0 && longAt(qu, last)) reject = true;
                    if (qlen == QMAX) { over = true; return; }
                    int wt = pb >= 16 ? 7 : min(7, max(0, pos - qa - 1));
                    qu |= (uint64_t)r << (8 + 6 * qlen) | (uint64_t)wt << (11 + 6 * qlen);
                    qlen++;
                    qu = (qu & ~15ULL) | qlen;
                };
                bApp(pb + 1, cB1); bApp(pb + 2, cB2);
                if (reject) continue;
                if (over) { overflows++; continue; }
                int p = (__builtin_popcount(cB1) != 1 && pb + 1 >= 11) ? pb + 1 : (__builtin_popcount(cB2) != 1 && pb + 2 >= 11) ? pb + 2 : 0;
                bool ns = ph == 0 && p > 0;
                int nph = (ph == 0 && p == 0) ? 0 : 1;
                for (auto [a2, cA] : adj[a]) {
                    if (jOf(a2) != 31) continue;
                    if (restrictA && qa >= 11 && __builtin_popcount(cA) != 1) continue;
                    if (qa <= 10 && (int)(nh >> (4 * (qa - 1)) & 15) != cA) continue;
                    bool bad = false;
                    for (int y = 0; y < R; y++)
                        if (!getenv("NOMID") && !(getenv("NOEND") && jOf(b2) == 0) && (c1 >> y & 1) && (cB2 >> y & 1) && (cA & ~(1 << y))) bad = true;
                    if (bad) continue;
                    uint64_t nqu = qu;
                    int ni = qidx;
                    if (restrictA && qa >= 11) {
                        int r = __builtin_ctz(cA);
                        if (ni == 0) { if (qlen < 1 || rowAt(qu, 0) != r) continue; ni = 1; }
                        else if (rowAt(qu, ni - 1) == r) {}
                        else if (ni < qlen && rowAt(qu, ni) == r && waitAt(cur.qu, ni) == 0 && (ni < (int)(cur.qu & 15))) ni++;
                        else continue;
                    }
                    nqu = (nqu & ~(15ULL << 4)) | ((uint64_t)ni << 4);
                    for (int j = 0; j < (int)(nqu & 15); j++) { int w = nqu >> (11 + 6 * j) & 7; if (w > 0 && j < (int)(cur.qu & 15)) nqu -= 1ULL << (11 + 6 * j); }
                    uint64_t nhh = qa + 1 > 10 && pb + 2 > 10 ? 0 : nh;
                    int t = getP({a2, b2, c1, nph, nhh, nqu}, {(int)i, cA, cB1, cB2});
                    padj[i].push_back({t, ns}); plab[i].push_back({cA, cB1, cB2});
                    edges++;
                }
            }
        if (pst.size() > 30000000) { printf("too many product states\n"); return 0; }
    }
    if (getenv("CERT")) {
        FILE* fo = fopen(getenv("CERT"), "wb");
        for (auto& x : pst) {
            u128 A = id2s[x.a], B = id2s[x.b];
            uint64_t al = (uint64_t)A, bl = (uint64_t)B; uint32_t am = (uint32_t)(A >> 64), bm = (uint32_t)(B >> 64);
            unsigned char c1 = x.c1, ph = x.ph;
            fwrite(&al, 8, 1, fo); fwrite(&am, 4, 1, fo); fwrite(&bl, 8, 1, fo); fwrite(&bm, 4, 1, fo);
            fwrite(&c1, 1, 1, fo); fwrite(&ph, 1, 1, fo); fwrite(&x.head, 8, 1, fo); fwrite(&x.qu, 8, 1, fo);
        }
        fclose(fo);
        printf("certificate: %zu product states written\n", pst.size());
    }    int PS = pst.size();
    printf("product states=%d edges=%lld queue overflows=%lld max queue length=%d\n", PS, edges, overflows, maxq);
    if (getenv("TRACE")) {
        string str = getenv("TRACE");
        auto hx = [&](int i) { char ch = str[i]; return ch <= 57 ? ch - 48 : ch - 87; };
        set<int> cur;
        for (int s0 = 0; s0 < PS; s0++) if (ppar[s0][0] < 0 && ppar[s0][1] == hx(0)) cur.insert(s0);
        printf("start states %zu\n", cur.size());
        for (int m = 1; 2 * m < (int)str.size(); m++) {
            set<int> nx;
            for (int u : cur) for (size_t e = 0; e < padj[u].size(); e++) { auto& l = plab[u][e]; if (l[0] == hx(m) && l[1] == hx(2 * m - 1) && l[2] == hx(2 * m)) nx.insert(padj[u][e].first); }
            printf("step %d: %zu states", m, nx.size()); for (int u : nx) printf(" [j=%d E=%d]", jOf(pst[u].b), ((int)(id2s[pst[u].b] >> 69) & 7) - 1); printf("\n");
            cur = nx;
        }
    }
    long long acc = 0;
    for (int s = 0; s < PS; s++) if (jOf(pst[s].b) == 0) {
        if (acc < 10) {
            string A, B; int u = s;
            while (u >= 0) { auto& p = ppar[u]; if (p[0] < 0) { A += "0123456789abcdef"[p[1]]; B += "0123456789abcdef"[p[1]]; break; } A += "0123456789abcdef"[p[1]]; B += "0123456789abcdef"[p[3]]; B += "0123456789abcdef"[p[2]]; u = p[0]; }
            reverse(A.begin(), A.end()); reverse(B.begin(), B.end());
            printf("  accepted: n=%zu A=%s\n            B=%s\n", B.size(), A.c_str(), B.c_str());
        }
        acc++;
    }
    printf("W=%d: complete odd-length configurations with excess 2 surviving all checks: %lld\n", W, acc);
}





