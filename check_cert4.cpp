// Independent checker for the certificate of T(n,4) <= n+2 (n >= 2).
// Certificate: records (uint64 state, int8 F).
// State: bits 4i..4i+3 = column i of the window (i = 0 oldest, i = 9 newest), rows as bits;
//        bits 49-50 = number of columns read, capped at 2;
//        bits 51-52, 53-54 = split-pair flags for rows (0,2|1) and (1,3|2): bit 0 = pair seen, bit 1 = middle point seen.
// The checker recomputes every transition from the rules and verifies:
//   (1) the empty start state has F = 0;
//   (2) every allowed successor is in the certificate with F(t) >= F(s) + |c| - 1;
//   (3) F(s) <= 2 whenever at least two columns have been read.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <unordered_map>
using namespace std;

const int W = 10;

static long long sq(long long v) { return v * v; }

static bool isoTriangle(int x1, int y1, int x2, int y2, int x3, int y3) {
    long long area2 = (long long)(x2 - x1) * (y3 - y1) - (long long)(x3 - x1) * (y2 - y1);
    if (area2 == 0) return false;
    long long a = sq(x2 - x3) + sq(y2 - y3);
    long long b = sq(x1 - x3) + sq(y1 - y3);
    long long c = sq(x1 - x2) + sq(y1 - y2);
    return a == b || b == c || a == c;
}

int main(int argc, char** argv) {
    FILE* fi = fopen(argv[1], "rb");
    if (!fi) { printf("cannot open certificate\n"); return 1; }
    unordered_map<uint64_t, int> F;
    uint64_t st; signed char f;
    while (fread(&st, 8, 1, fi) == 1 && fread(&f, 1, 1, fi) == 1) F[st] = f;
    fclose(fi);
    printf("states in certificate: %zu\n", F.size());
    long long bad = 0, checked = 0;
    auto it0 = F.find(0);
    if (it0 == F.end() || it0->second != 0) { printf("FAIL: start state missing or F != 0\n"); bad++; }
    for (auto& kv : F) {
        uint64_t s = kv.first;
        int fs = kv.second;
        int cnt = (s >> 49) & 3;
        int fl[2] = {(int)((s >> 51) & 3), (int)((s >> 53) & 3)};
        if ((s >> 40 & 0x1FF) || (s >> 55)) { printf("FAIL: malformed state\n"); bad++; continue; }
        if (cnt >= 2 && fs > 2) { printf("FAIL: F=%d > 2 at a state with >= 2 columns\n", fs); bad++; }
        vector<pair<int, int>> pts;
        for (int i = 0; i < W; i++)
            for (int y = 0; y < 4; y++)
                if (s >> (4 * i + y) & 1) pts.push_back({i, y});
        for (int c = 0; c < 16; c++) {
            bool ok = true;
            int nfl[2];
            for (int k = 0; k < 2 && ok; k++) {
                bool pairSeen = fl[k] & 1, midSeen = fl[k] & 2;
                bool pairNew = (c >> k & 1) && (c >> (k + 2) & 1), midNew = c >> (k + 1) & 1;
                if ((pairSeen && midNew) || (midSeen && pairNew)) ok = false;
                nfl[k] = (pairSeen || pairNew ? 1 : 0) | (midSeen || midNew ? 2 : 0);
            }
            if (!ok) continue;
            vector<pair<int, int>> all = pts;
            size_t old = all.size();
            for (int y = 0; y < 4; y++) if (c >> y & 1) all.push_back({W, y});
            for (size_t k = old; k < all.size() && ok; k++)
                for (size_t i = 0; i < k && ok; i++)
                    for (size_t j = i + 1; j < k && ok; j++)
                        if (isoTriangle(all[i].first, all[i].second, all[j].first, all[j].second, all[k].first, all[k].second)) ok = false;
            if (!ok) continue;
            uint64_t t = (s & ((1ULL << 40) - 1)) >> 4;
            t |= (uint64_t)c << (4 * (W - 1));
            t |= (uint64_t)(cnt + 1 > 2 ? 2 : cnt + 1) << 49;
            t |= (uint64_t)nfl[0] << 51 | (uint64_t)nfl[1] << 53;
            checked++;
            auto jt = F.find(t);
            int w = __builtin_popcount(c) - 1;
            if (jt == F.end()) { if (bad < 5) printf("FAIL: successor missing\n"); bad++; }
            else if (jt->second < fs + w) { if (bad < 5) printf("FAIL: potential not monotone\n"); bad++; }
        }
    }
    printf("transitions checked: %lld, failures: %lld\n", checked, bad);
    printf(bad ? "CERTIFICATE REJECTED\n" : "CERTIFICATE ACCEPTED: |S| <= n+2 for every isosceles-free S in a 4 x n grid, n >= 2\n");
    return bad ? 1 : 0;
}
