#include <bits/stdc++.h>
using namespace std;

int L;
vector<pair<int, int>> P;
vector<int> cols;
vector<long long> cnt;
vector<vector<string>> samples;

int tUp(int k) {
    if (k == 1) return 3;
    if (k <= 10) return 2;
    if (k == 11) return 1;
    if (k <= 13) return 2;
    return k % 2 ? 1 : 2;
}
int tLow(int k) { return k % 2 ? 0 : 1; }

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

bool addOK(int x, int c) {
    vector<pair<int, int>> N;
    for (int y = 0; y < 4; y++) if (c >> y & 1) N.push_back({x, y});
    vector<pair<int, int>> A = P;
    for (auto& p : N) {
        for (size_t i = 0; i < A.size(); i++)
            for (size_t j = i + 1; j < A.size(); j++)
                if (iso(A[i].first, A[i].second, A[j].first, A[j].second, p.first, p.second)) return false;
        A.push_back(p);
    }
    return true;
}

void dfs(int k, int E) {
    if (k > 0) {
        cnt[k]++;
        if (samples[k].size() < (getenv("ALL") ? 100000u : 12u)) {
            string s;
            for (int c : cols) s += "0123456789abcdef"[c];
            samples[k].push_back(s);
        }
    }
    if (k == L) return;
    int x = k + 1;
    for (int c = 0; c < 16; c++) {
        int e = E + __builtin_popcount(c) - 1;
        if (e > tUp(x) || e < tLow(x)) continue;
        if (!addOK(x, c)) continue;
        size_t before = P.size();
        for (int y = 0; y < 4; y++) if (c >> y & 1) P.push_back({x, y});
        cols.push_back(c);
        dfs(k + 1, e);
        cols.pop_back();
        P.resize(before);
    }
}

int main(int argc, char** argv) {
    L = atoi(argv[1]);
    cnt.assign(L + 1, 0);
    samples.assign(L + 1, {});
    dfs(0, 0);
    for (int k = 1; k <= L; k++) printf("L=%d prefixes=%lld\n", k, cnt[k]);
    for (auto& s : samples[L]) printf("  %s\n", s.c_str());
}

