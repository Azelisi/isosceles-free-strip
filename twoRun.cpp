#include <bits/stdc++.h>
using namespace std;
bool iso(pair<int,int> a, pair<int,int> b, pair<int,int> c) {
    long long cr = (long long)(b.first - a.first) * (c.second - a.second) - (long long)(b.second - a.second) * (c.first - a.first);
    if (!cr) return false;
    auto d = [](pair<int,int> p, pair<int,int> q) { return (p.first - q.first) * (p.first - q.first) + (p.second - q.second) * (p.second - q.second); };
    int x = d(a, b), y = d(b, c), z = d(a, c); return x == y || y == z || x == z;
}
bool ok(const vector<int>& cols) {
    vector<pair<int,int>> P; int n = cols.size();
    for (int x = 0; x < n; x++) for (int y = 0; y < 4; y++) if (cols[x] >> y & 1) P.push_back({x, y});
    for (size_t i = 0; i < P.size(); i++) for (size_t j = i + 1; j < P.size(); j++) for (size_t k = j + 1; k < P.size(); k++) if (iso(P[i], P[j], P[k])) return false;
    return true;
}
string nm(int c) { if (__builtin_popcount(c) == 1) return to_string(__builtin_ctz(c)); string s = "{"; for (int y = 0; y < 4; y++) if (c >> y & 1) s += char('0' + y); return s + "}"; }
string desc(const vector<int>& cols) {
    string s; int n = cols.size(), i = 0;
    while (i < n) { int j = i; if (__builtin_popcount(cols[i]) == 1) while (j + 1 < n && cols[j + 1] == cols[i]) j++; s += nm(cols[i]); if (j > i) s += "^" + to_string(j - i + 1); s += " "; i = j + 1; }
    return s;
}
int main(int argc, char** argv) {
    int N1 = atoi(argv[1]), N2 = atoi(argv[2]);
    vector<int> pairs; for (int c = 0; c < 16; c++) if (__builtin_popcount(c) == 2) pairs.push_back(c);
    for (int n = N1; n <= N2; n += 2) {
        set<string> found; int cnt = 0;
        for (int h1 : pairs) for (int h2 : pairs) for (int r = 0; r < 4; r++) for (int s = 0; s < 4; s++) for (int a = 1; a <= n - 2; a++) {
            int b = n - 2 - a;
            if (b > 0 && s == r) continue;
            if (b == 0 && s != 0) continue;
            vector<int> cols{h1}; for (int i = 0; i < a; i++) cols.push_back(1 << r); for (int i = 0; i < b; i++) cols.push_back(1 << s); cols.push_back(h2);
            if (!ok(cols)) continue;
            cnt++;
            if (argc > 3) found.insert(desc(cols));
        }
        printf("n=%d valid two-run sets=%d (formula 2n+16=%d)\n", n, cnt, 2 * n + 16);
        for (auto& f : found) printf("   %s\n", f.c_str());
    }
}
