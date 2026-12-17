// Independent checker for the two-speed product certificates.
//   check_two pre <W> cert_pre.bin   prefix lemma (auto4two): no state reached 6 steps after the first defect
//   check_two fin <W> cert_fin.bin   odd case (auto4fin): no complete configuration with excess 2
// A certificate is a set of product states. The checker recomputes every transition from the rules
// (base automaton: window triangles, split-pair flags, excess profile; product: head copy, single
// columns, run-row queue, switch waiting, midpoint triangle (1,y),(2m-1,y),(m,z)) and verifies that
// the set contains the start states, is closed under transitions and contains no bad state.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <unordered_map>
#include <unordered_set>
using namespace std;

typedef unsigned __int128 u128;
int W;
bool FIN;

struct BS { uint64_t win; uint32_t meta; };
static u128 enc(const BS& s) { return (u128)s.win | ((u128)s.meta << 64); }
static BS dec(u128 x) { return {(uint64_t)x, (uint32_t)(x >> 64)}; }

static long long sq(long long v) { return v * v; }
static bool isoTriangle(int x1, int y1, int x2, int y2, int x3, int y3) {
    long long area2 = (long long)(x2 - x1) * (y3 - y1) - (long long)(x3 - x1) * (y2 - y1);
    if (area2 == 0) return false;
    long long a = sq(x2 - x3) + sq(y2 - y3), b = sq(x1 - x3) + sq(y1 - y3), c = sq(x1 - x2) + sq(y1 - y2);
    return a == b || b == c || a == c;
}

static int tUpper(int P, bool exact) {
    if (!exact) return P % 2 ? 1 : 2;
    if (P == 1) return 3;
    if (P <= 10) return 2;
    if (P == 11) return 1;
    if (P <= 13) return 2;
    return P % 2 ? 1 : 2;
}
static int tSmall(int r) { return r == 1 ? 3 : r <= 10 ? 2 : r == 11 ? 1 : 2; }

struct Edge { u128 t; int c; };
struct HH { size_t operator()(u128 x) const { return (uint64_t)x * 0x9E3779B97F4A7C15ULL ^ (uint64_t)(x >> 64) * 0xC2B2AE3D27D4EB4FULL; } };
unordered_map<u128, vector<Edge>, HH> baseCache;

static const vector<Edge>& baseSucc(u128 sx) {
    auto it = baseCache.find(sx);
    if (it != baseCache.end()) return it->second;
    vector<Edge> out;
    BS s = dec(sx);
    int kk = s.meta & 31;
    int E = (int)(s.meta >> 5 & 7) - (FIN ? 1 : 0);
    int fl[2] = {(int)(s.meta >> 8 & 3), (int)(s.meta >> 10 & 3)};
    int j = FIN ? (int)(s.meta >> 12 & 31) : 31;
    bool exact = kk < 16;
    int P = exact ? kk + 1 : (kk == 16 ? 17 : 16);
    int nkk = kk < 16 ? kk + 1 : (kk ^ 1);
    if (!(FIN && j == 0)) {
        vector<pair<int, int>> pts;
        for (int i = 0; i < W; i++)
            for (int y = 0; y < 4; y++)
                if (s.win >> (4 * i + y) & 1) pts.push_back({i, y});
        for (int c = 0; c < 16; c++) {
            int e = E + __builtin_popcount(c) - 1;
            int up = tUpper(P, exact);
            if (FIN && j == 1) up = 2;
            if (e > up) continue;
            vector<int> targets;
            int low = P % 2 ? 0 : 1;
            if (!FIN) { if (e >= low) targets.push_back(31); }
            else if (j == 31) { if (e >= low) targets.push_back(31); if (e >= 2 - tSmall(14)) targets.push_back(14); }
            else { int r = j - 1; if (r == 0 ? e == 2 : e >= 2 - tSmall(r)) targets.push_back(r); }
            if (targets.empty()) continue;
            bool ok = true;
            int nfl[2];
            for (int k = 0; k < 2; k++) {
                bool pairSeen = fl[k] & 1, midSeen = fl[k] & 2;
                bool pairNew = (c >> k & 1) && (c >> (k + 2) & 1), midNew = c >> (k + 1) & 1;
                if ((pairSeen && midNew) || (midSeen && pairNew)) ok = false;
                nfl[k] = (pairSeen || pairNew ? 1 : 0) | (midSeen || midNew ? 2 : 0);
            }
            if (!ok) continue;
            vector<pair<int, int>> all = pts;
            size_t old = all.size();
            for (int y = 0; y < 4; y++) if (c >> y & 1) all.push_back({W, y});
            for (size_t q = old; q < all.size() && ok; q++)
                for (size_t a = 0; a < q && ok; a++)
                    for (size_t b = a + 1; b < q && ok; b++)
                        if (isoTriangle(all[a].first, all[a].second, all[b].first, all[b].second, all[q].first, all[q].second)) ok = false;
            if (!ok) continue;
            for (int jt : targets) {
                if (FIN && P >= 11 && (jt == 31 || jt >= 10) && __builtin_popcount(c) != 1) continue;
                BS t;
                t.win = (s.win >> 4) | ((uint64_t)c << (4 * (W - 1)));
                t.meta = nkk | ((uint32_t)(e + (FIN ? 1 : 0)) << 5) | (nfl[0] << 8) | (nfl[1] << 10) | (FIN ? (uint32_t)jt << 12 : 0);
                out.push_back({enc(t), c});
            }
        }
    }
    return baseCache[sx] = out;
}

struct PS { u128 a, b; int c1, ph; uint64_t head, qu; };
struct PH { size_t operator()(const PS& p) const { HH h; return h(p.a) ^ h(p.b) * 31 ^ p.head * 0x9E3779B97F4A7C15ULL ^ p.qu * 0xBF58476D1CE4E5B9ULL ^ (p.c1 * 64 + p.ph) * 0x94D049BB133111EBULL; } };
struct PE { bool operator()(const PS& x, const PS& y) const { return x.a == y.a && x.b == y.b && x.c1 == y.c1 && x.ph == y.ph && x.head == y.head && x.qu == y.qu; } };

static int colsRead(u128 x) { return (int)(uint32_t)(x >> 64) & 31; }
static int jOf(u128 x) { return FIN ? (int)((uint32_t)(x >> 64) >> 12 & 31) : 31; }

int main(int argc, char** argv) {
    FIN = strcmp(argv[1], "fin") == 0;
    W = atoi(argv[2]);
    FILE* fi = fopen(argv[3], "rb");
    if (!fi) { printf("cannot open certificate\n"); return 1; }
    unordered_set<PS, PH, PE> cert;
    while (true) {
        uint64_t al, bl, h, q; uint32_t am, bm; unsigned char c1, ph;
        if (fread(&al, 8, 1, fi) != 1) break;
        fread(&am, 4, 1, fi); fread(&bl, 8, 1, fi); fread(&bm, 4, 1, fi);
        fread(&c1, 1, 1, fi); fread(&ph, 1, 1, fi); fread(&h, 8, 1, fi); fread(&q, 8, 1, fi);
        cert.insert({(u128)al | ((u128)am << 64), (u128)bl | ((u128)bm << 64), c1, ph, h, q});
    }
    fclose(fi);
    printf("states in certificate: %zu\n", cert.size());
    long long fails = 0, trans = 0;
    auto need = [&](const PS& x, const char* why) {
        if (!cert.count(x)) { if (fails < 5) printf("FAIL: missing %s state\n", why); fails++; }
    };
    BS start = {0, FIN ? (1u << 5) | (31u << 12) : 0u};
    for (auto& e : baseSucc(enc(start))) need({e.t, e.t, e.c, 0, (uint64_t)e.c, 0}, "start");
    for (const PS& cur : cert) {
        if (!FIN && (cur.ph == 7 || cur.ph == 15)) { if (fails < 5) printf("FAIL: state 6 steps after a defect\n"); fails++; continue; }
        if (FIN && jOf(cur.b) == 0) { if (fails < 5) printf("FAIL: complete configuration with excess 2\n"); fails++; continue; }
        int pb = colsRead(cur.b), qa = colsRead(cur.a) + 1, ph = cur.ph;
        bool restrictA = FIN ? true : ph <= 6;
        int oldLen = cur.qu & 15;
        for (auto& e1 : baseSucc(cur.b))
            for (auto& e2 : baseSucc(e1.t)) {
                int cB1 = e1.c, cB2 = e2.c;
                uint64_t nh = cur.head;
                if (pb + 1 <= 10) nh |= (uint64_t)cB1 << (4 * pb);
                if (pb + 2 <= 10) nh |= (uint64_t)cB2 << (4 * (pb + 1));
                uint64_t qu = cur.qu;
                int len = oldLen;
                auto row = [&](int k) { return (int)(qu >> (8 + 6 * k) & 3); };
                auto lng = [&](int k) { return (int)(qu >> (10 + 6 * k) & 1); };
                bool reject = false, stop = false, overflow = false;
                int posB[2] = {pb + 1, pb + 2}, colB[2] = {cB1, cB2};
                for (int z = 0; z < 2; z++) {
                    int pos = posB[z], c = colB[z];
                    if (ph != 0 || stop) break;
                    if (pos >= 11 && __builtin_popcount(c) != 1) { stop = true; break; }
                    if (pos < 11) continue;
                    int r = __builtin_ctz(c);
                    if (len > 0 && row(len - 1) == r) {
                        if (!lng(len - 1)) {
                            for (int k = 0; k + 1 < len; k++) if (row(k) == r) reject = true;
                            qu |= 1ULL << (10 + 6 * (len - 1));
                        }
                        continue;
                    }
                    int last = -1;
                    for (int k = 0; k < len; k++) if (row(k) == r) last = k;
                    if (last >= 0 && lng(last)) reject = true;
                    if (len == 8) { overflow = true; break; }
                    int wt = pb >= 16 ? 7 : max(0, min(7, pos - qa - 1));
                    qu |= ((uint64_t)r << (8 + 6 * len)) | ((uint64_t)wt << (11 + 6 * len));
                    len++;
                    qu = (qu & ~15ULL) | len;
                }
                if (reject) continue;
                if (overflow) { if (fails < 5) printf("FAIL: queue overflow\n"); fails++; continue; }
                int p = 0;
                if (pb + 1 >= 11 && __builtin_popcount(cB1) != 1) p = pb + 1;
                else if (pb + 2 >= 11 && __builtin_popcount(cB2) != 1) p = pb + 2;
                int nph = FIN ? ((ph == 0 && p == 0) ? 0 : 1) : (ph == 0 ? (p == 0 ? 0 : (p >= 16 ? 1 : 9)) : ph + 1);
                for (auto& ea : baseSucc(cur.a)) {
                    int cA = ea.c;
                    if (FIN && jOf(ea.t) != 31) continue;
                    if (restrictA && qa >= 11 && __builtin_popcount(cA) != 1) continue;
                    if (qa <= 10 && (int)(nh >> (4 * (qa - 1)) & 15) != cA) continue;
                    bool tri = false;
                    for (int y = 0; y < 4; y++)
                        if ((cur.c1 >> y & 1) && (cB2 >> y & 1) && (cA & ~(1 << y))) tri = true;
                    if (tri) continue;
                    int idx = qu >> 4 & 15;
                    if (restrictA && qa >= 11) {
                        int r = __builtin_ctz(cA);
                        if (idx == 0) { if (len < 1 || row(0) != r) continue; idx = 1; }
                        else if (row(idx - 1) == r) {}
                        else if (idx < len && row(idx) == r && (cur.qu >> (11 + 6 * idx) & 7) == 0 && idx < oldLen) idx++;
                        else continue;
                    }
                    uint64_t nq = (qu & ~(15ULL << 4)) | ((uint64_t)idx << 4);
                    for (int k = 0; k < oldLen; k++) if (nq >> (11 + 6 * k) & 7) nq -= 1ULL << (11 + 6 * k);
                    uint64_t nhead = (qa + 1 > 10 && pb + 2 > 10) ? 0 : nh;
                    trans++;
                    need({ea.t, e2.t, cur.c1, nph, nhead, nq}, "successor");
                }
            }
    }
    printf("base states evaluated: %zu, product transitions checked: %lld, failures: %lld\n", baseCache.size(), trans, fails);
    printf(fails ? "CERTIFICATE REJECTED\n" : FIN ? "CERTIFICATE ACCEPTED: no odd configuration with excess 2 (under the prefix-lemma structure)\n" : "CERTIFICATE ACCEPTED: prefix lemma (no defect at position >= 11 followed by 6 more steps)\n");
    return fails ? 1 : 0;
}

