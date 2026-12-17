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
    auto pack = [&](uint64_t win, int kk, int E, int s0, int s1) {
        return (u128)win | ((u128)(kk | (E << 5) | (s0 << 8) | (s1 << 10)) << 64);
    };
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
    getId(pack(0, 0, 0, 0, 0));
    for (size_t i = 0; i < id2s.size(); i++) {
        u128 s = id2s[i];
        uint64_t win = (uint64_t)s; uint32_t meta = (uint32_t)(s >> 64);
        int kk = meta & 31, E = meta >> 5 & 7, st0 = meta >> 8 & 3, st1 = meta >> 10 & 3;
        int pos = kk < KCAP ? kk + 1 : KCAP + ((kk - KCAP + 1) & 1);
        int realPosParity = pos & 1;
        for (int c = 0; c < 16; c++) {
            int e = E + __builtin_popcount(c) - 1;
            int up = pos < KCAP ? tUp(pos) : (realPosParity ? 1 : 2);
            int lo = realPosParity ? 0 : 1;
            if (e > up || e < lo) continue;
            int n0, n1;
            if (!pairUpd(st0, (c & 1) && (c & 4), c & 2, n0)) continue;
            if (!pairUpd(st1, (c & 2) && (c & 8), c & 4, n1)) continue;
            if (!localOK(win, c)) continue;
            uint64_t nwin = (R * W == 64 ? (win >> R) : (win >> R)) | ((uint64_t)c << (R * (W - 1)));
            int nk = pos;
            if (pos > KCAP) nk = KCAP + ((pos - KCAP) & 1);
            size_t before = id2s.size(); int t = getId(pack(nwin, nk, e, n0, n1)); if (id2s.size() > before) par[t] = {(int)i, c};
            adj[i].push_back({t, c});
        }
    }
    int NS = id2s.size();
    printf("W=%d states=%d\n", W, NS);
    vector<int> cont(NS, 0);
    for (bool ch = true; ch;) {
        ch = false;
        for (int s = 0; s < NS; s++) {
            int best = 0;
            for (auto [t, c] : adj[s]) best = max(best, min(C, cont[t] + 1));
            if (best > cont[s]) { cont[s] = best; ch = true; }
        }
    }
    long long viol = 0;
    map<int, long long> byPos;
    for (int s = 0; s < NS; s++) {
        int kk = (int)(id2s[s] >> 64) & 31;
        int pos = kk < KCAP ? kk + 1 : 99;
        if (pos < 11) continue;
        for (auto [t, c] : adj[s])
            if (__builtin_popcount(c) != 1 && cont[t] >= C) { viol++; byPos[pos]++;
                if (viol % 30 == 1) { string a; for (int u = s; par[u].first >= 0; u = par[u].first) a += "0123456789abcdef"[par[u].second]; reverse(a.begin(), a.end()); string b; b += "0123456789abcdef"[c]; int u = t; for (int i = 0; i < C; i++) { int bt = -1, bc = 0; for (auto [v, cc] : adj[u]) if (cont[v] >= C - 1 - i) { bt = v; bc = cc; break; } if (bt < 0) break; b += "0123456789abcdef"[bc]; u = bt; } printf("    %s | %s\n", a.c_str(), b.c_str()); } }
    }
    printf("non-single columns at position >= 11 followed by >= %d more columns: %lld\n", C, viol);
    for (auto [p, v] : byPos) printf("  position %s: %lld\n", p == 99 ? ">=17" : to_string(p).c_str(), v);
}


