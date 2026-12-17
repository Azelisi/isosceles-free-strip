#include <bits/stdc++.h>
using namespace std;

int maxL;
vector<int> col;
vector<long long> cnt;
const int TW = 8;
map<int, set<string>> tails;
map<int, long long> impure;
map<int, vector<string>> samples;

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (long long)(ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (long long)(bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (long long)(ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

int pc(int c) { return __builtin_popcount(c); }
bool isD(int c) { return c == 3 || c == 6; }
int farSingle(int d) { return d == 3 ? 4 : 1; }

int tUp(int k) {
    if (k == 1 || k == 2) return 2;
    if (k == 3 || k == 4) return 1;
    return k % 2 ? 1 : 2;
}

bool newColOK(int k) {
    int c = col[k];
    vector<pair<int, int>> P;
    for (int x = 1; x < k; x++)
        for (int y = 0; y < 3; y++) if (col[x] >> y & 1) P.push_back({x, y});
    vector<int> ys;
    for (int y = 0; y < 3; y++) if (c >> y & 1) ys.push_back(y);
    for (size_t i = 0; i < ys.size(); i++)
        for (size_t j = i + 1; j < ys.size(); j++)
            for (auto& p : P) if (iso(k, ys[i], k, ys[j], p.first, p.second)) return false;
    for (int y : ys)
        for (size_t i = 0; i < P.size(); i++)
            for (size_t j = i + 1; j < P.size(); j++)
                if (iso(k, y, P[i].first, P[i].second, P[j].first, P[j].second)) return false;
    return true;
}

bool structOK(int k) {
    int c = col[k];
    if ((c & 5) == 5) return false;
    if (k >= 2 && isD(c) && isD(col[k - 1])) return false;
    if (k >= 3 && isD(c) && isD(col[k - 2])) return false;
    if (k == 2 && c != farSingle(col[1])) return false;
    if (k >= 3) {
        int x = k - 1;
        if (isD(col[x]) && x >= 2) {
            int l = col[x - 1], r = col[x + 1];
            bool okp = (l == 0 && r == farSingle(col[x])) || (r == 0 && l == farSingle(col[x]));
            if (!okp) return false;
        }
        if (col[x] == 0) {
            int nd = (x >= 1 && isD(col[x - 1])) + isD(col[x + 1]);
            if (nd != 1) return false;
        }
    }
    return true;
}

long long cmpCount = 0, cmpBad = 0;
bool localOK(int k) {
    int c = col[k];
    vector<pair<int, int>> P;
    for (int x = max(1, k - TW); x < k; x++)
        for (int y = 0; y < 3; y++) if (col[x] >> y & 1) P.push_back({x, y});
    vector<int> ys;
    for (int y = 0; y < 3; y++) if (c >> y & 1) ys.push_back(y);
    for (size_t i = 0; i < ys.size(); i++)
        for (size_t j = i + 1; j < ys.size(); j++)
            for (auto& p : P) if (iso(k, ys[i], k, ys[j], p.first, p.second)) return false;
    for (int y : ys)
        for (size_t i = 0; i < P.size(); i++)
            for (size_t j = i + 1; j < P.size(); j++)
                if (iso(k, y, P[i].first, P[i].second, P[j].first, P[j].second)) return false;
    if (k % 2 == 1 && (c & 3)) return false;
    if (c & 4)
        for (int q = k - TW; q < k; q++)
            if (k - q >= 5 && 2 * q - k >= 2 && (col[q] & 3)) return false;
    return true;
}

void dfs(int k, int E) {
    if (k > maxL) return;
    for (int c = 0; c < 8; c++) {
        col[k] = c;
        int Ek = E + pc(c) - 1;
        if (Ek > tUp(k)) continue;
        if (k % 2 == 0 && Ek < 1) continue;
        if (Ek < 0) continue;
        if (k == 1 && !isD(c)) continue;
        if (k == 1 && c != 3) continue;
        if (!structOK(k)) continue;
        bool full = newColOK(k);
        if (k >= 19) { cmpCount++; if (full != localOK(k)) { cmpBad++; printf("MISMATCH at k=%d c=%d full=%d\n", k, c, full); } }
        if (!full) continue;
        cnt[k]++;
        if (k > TW + 1) {
            for (int x = 2; x <= k - TW; x++) if (col[x] != 4) { impure[k]++; break; }
            string t;
            for (int x = k - TW + 1; x <= k; x++) t += char('0' + col[x]);
            tails[k].insert(t);
        }
        if (samples[k].size() < 6) {
            string s;
            for (int y = 2; y >= 0; y--) {
                for (int x = 1; x <= k; x++) s += (col[x] >> y & 1) ? 'X' : '.';
                if (y) s += '/';
            }
            samples[k].push_back(s);
        }
        dfs(k + 1, Ek);
    }
    col[k] = 0;
}

int main(int argc, char** argv) {
    maxL = atoi(argv[1]);
    col.assign(maxL + 3, 0);
    cnt.assign(maxL + 2, 0);
    dfs(1, 0);
    for (int k = 1; k <= maxL; k++) {
        printf("L=%d prefixes=%lld\n", k, cnt[k]);
        if (k > TW + 1) printf("   tails=%zu impure=%lld\n", tails[k].size(), impure[k]);
    }
    int neq = 0;
    for (int k = TW + 2; k + 2 <= maxL; k++) if (tails[k] != tails[k + 2]) { neq++; printf("Tails(%d)!=Tails(%d)\n", k, k + 2); }
    long long imp = 0; for (auto& kv : impure) imp += kv.second;
    printf("compared=%lld mismatches=%lld tail-period-violations=%d impure-prefixes=%lld\n", cmpCount, cmpBad, neq, imp);
    for (auto& t : tails[maxL]) printf("  tail L=%d: %s\n", maxL, t.c_str());
    for (auto& t : tails[maxL - 1]) printf("  tail L=%d: %s\n", maxL - 1, t.c_str());
}


