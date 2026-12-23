#include <bits/stdc++.h>
using namespace std;

int R, W, CM;
int MODE;

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

bool colOK(int c) {
    if (MODE != 1) return true;
    for (int y = 0; y + 2 < R; y++) if ((c >> y & 1) && (c >> (y + 2) & 1)) return false;
    return true;
}

int step(uint64_t s, int c) {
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
                if (iso(A[a].first, A[a].second, A[b].first, A[b].second, A[d].first, A[d].second)) return 0;
    return 1;
}

int main(int argc, char** argv) {
    R = atoi(argv[1]);
    W = atoi(argv[2]);
    MODE = argc > 3 ? atoi(argv[3]) : 0; int NOPAIR = MODE; const int SH = 48; const uint64_t LOW = (1ULL << (R * W)) - 1;
    CM = 1 << R;
    vector<int> cols;
    for (int c = 0; c < CM; c++) if (colOK(c)) cols.push_back(c);
    unordered_map<uint64_t, vector<pair<uint64_t, int>>> adj;
    unordered_map<uint64_t, int> F; unordered_map<uint64_t, pair<uint64_t,int>> PR;
    deque<uint64_t> q;
    F[0] = 0;
    q.push_back(0);
    while (!q.empty()) {
        uint64_t s = q.front(); q.pop_front();
        auto& e = adj[s];
        for (int c : cols) {
            int flag = s >> SH & 1, cnt = s >> (SH + 1) & 3;
            int st0 = s >> (SH + 3) & 3, st1 = s >> (SH + 5) & 3, nst0 = st0, nst1 = st1;
            if (MODE == 3) {
                auto upd = [&](int st, bool p, bool m, int& ns) { if (st == 3 && (p || m)) return false; if (st == 1 && m) return false; if (st == 2 && p) return false; if (st == 0) ns = p && m ? 3 : p ? 1 : m ? 2 : 0; return true; };
                if (!upd(st0, (c & 1) && (c & 4), c & 2, nst0)) continue;
                if (!upd(st1, (c & 2) && (c & 8), c & 4, nst1)) continue;
            }
            if (MODE == 2 && (c >> 1 & 1) && flag) continue;
            if (!step(s & LOW, c)) continue;
            int nflag = flag | (MODE == 2 && (c >> 1 & 1)), ncnt = min(cnt + 1, 2);
            uint64_t t = ((s & LOW) >> R) | ((uint64_t)c << (R * (W - 1))) | ((uint64_t)nflag << SH) | ((uint64_t)ncnt << (SH + 1)) | ((uint64_t)nst0 << (SH + 3)) | ((uint64_t)nst1 << (SH + 5));
            e.push_back({t, __builtin_popcount(c) - 1});
            if (!F.count(t)) { F[t] = INT_MIN / 2; q.push_back(t); }
        }
    }
    for (auto& kv : F) kv.second = INT_MIN / 2;
    F[0] = 0;
    int rounds = 0;
    while (true) {
        bool ch = false;
        for (auto& kv : adj) {
            int fs = F[kv.first];
            if (fs == INT_MIN / 2) continue;
            for (auto& [t, w] : kv.second) if (fs + w > F[t]) { F[t] = fs + w; PR[t] = {kv.first, (int)((t & LOW) >> (R * (W - 1)))}; ch = true; }
        }
        rounds++;
        int mx = INT_MIN;
        int mx2 = INT_MIN; for (auto& kv : F) { mx = max(mx, kv.second); if ((kv.first >> (SH + 1) & 3) == 2) mx2 = max(mx2, kv.second); }
        if (mx > 40) { uint64_t best = 0; for (auto& kv : F) if (kv.second == mx) best = kv.first; vector<int> cs; uint64_t cur = best; for (int i = 0; i < 60 && PR.count(cur); i++) { cs.push_back(PR[cur].second); cur = PR[cur].first; } reverse(cs.begin(), cs.end()); for (int y = R - 1; y >= 0; y--) { for (int c : cs) putchar(c >> y & 1 ? 88 : 46); putchar(10); } printf("R=%d W=%d mode=%d states=%zu: unbounded\n", R, W, NOPAIR, F.size()); return 0; }
        if (!ch && getenv("CERT")) { FILE* fo = fopen(getenv("CERT"), "wb"); for (auto& kv : F) { uint64_t st = kv.first; signed char f = (signed char)kv.second; fwrite(&st, 8, 1, fo); fwrite(&f, 1, 1, fo); } fclose(fo); printf("certificate: %zu states written\n", F.size()); }
        if (!ch) { if (getenv("SHOW")) { uint64_t best = 0; for (auto& kv : F) if ((kv.first >> (SH + 1) & 3) == 2 && kv.second == mx2) { best = kv.first; break; } vector<int> cs; uint64_t cur = best; for (int i = 0; i < 80 && PR.count(cur); i++) { cs.push_back(PR[cur].second); cur = PR[cur].first; } reverse(cs.begin(), cs.end()); for (int y = R - 1; y >= 0; y--) { for (int c : cs) putchar(c >> y & 1 ? 88 : 46); putchar(10); } } printf("R=%d W=%d mode=%d states=%zu: sup excess = %d, for n>=2: %d (rounds %d)\n", R, W, NOPAIR, F.size(), mx, mx2, rounds); return 0; }
    }
}






