// Step 2: all left ends of length K of an extremal set (even n large). Usage: leftend <K> [v]
#include <bits/stdc++.h>
using namespace std;
typedef pair<int,int> P2;
long long badA, badB, maxPieces2; map<string,long long> piecePat; int K; vector<int> cols; vector<P2> pts; long long nodes; map<string, long long> types; long long total;
bool iso(P2 a, P2 b, P2 c) {
    long long cr = (long long)(b.first - a.first) * (c.second - a.second) - (long long)(b.second - a.second) * (c.first - a.first);
    if (!cr) return false;
    auto d = [](P2 p, P2 q) { return (p.first - q.first) * (p.first - q.first) + (p.second - q.second) * (p.second - q.second); };
    int x = d(a, b), y = d(b, c), z = d(a, c); return x == y || y == z || x == z;
}
int f(int m) { if (m == 0) return 0; if (m == 11) return 1; if (m >= 15 && (m & 1)) return 1; return 2; }
bool stairOK() { int seen = 0, last = -1; for (int i = 17; i < (int)cols.size(); i++) { int y = __builtin_ctz(cols[i]); if (y != last) { if (seen >> y & 1) return false; seen |= 1 << y; last = y; } } return true; }
string name(int c) { if (!c) return "_"; if (__builtin_popcount(c) == 1) return to_string(__builtin_ctz(c)); string s = "{"; for (int y = 0; y < 4; y++) if (c >> y & 1) s += char('0' + y); return s + "}"; }
string typ() { string s; int i = 0, n = cols.size(); while (i < n) { int j = i; while (j < n && cols[j] == cols[i]) j++; s += name(cols[i]); if (j - i > 1) s += "^" + (j - i >= 4 ? string("L") : to_string(j - i)); s += " "; i = j; } return s; }
void dfs(int P) {
    nodes++; int c = cols.size();
    if (c == K) { total++; types[typ()]++;
        int empties = 0; for (int i = 1; i < K; i++) { int k = __builtin_popcount(cols[i]); if (k == 0) { empties++; if (i + 1 > 14) badA++; } else if (k > 1) badA++; }
        if (empties > 1) badA++;
        for (int y = 0; y < 4; y++) { vector<int> occ; for (int i = 0; i < K; i++) if (cols[i] >> y & 1) occ.push_back(i + 1);
            int pieces = 0; for (size_t j = 0; j < occ.size(); j++) { bool joined = false; if (j) { joined = true; for (int x = occ[j - 1] + 1; x < occ[j]; x++) if (cols[x - 1]) joined = false; } if (!joined) pieces++; }
            if (pieces >= 3) badB++;
            if (pieces >= 2) { maxPieces2++; string pat; vector<int> sz; int cur = 0; for (size_t j = 0; j < occ.size(); j++) { bool joined = false; if (j) { joined = true; for (int x = occ[j - 1] + 1; x < occ[j]; x++) if (cols[x - 1]) joined = false; } if (!joined && j) { sz.push_back(cur); cur = 0; } cur++; } sz.push_back(cur);
                for (size_t j = 0; j < sz.size(); j++) pat += (j ? "+" : "") + (sz[j] >= 4 ? string("L") : to_string(sz[j]));
                pat += " first@" + to_string(occ[0]) + (occ.size() > 1 ? " gap " + to_string(occ[sz[0]] - occ[sz[0] - 1]) : ""); piecePat[pat]++; } }
        return; }
    int x = c + 1;
    for (int col = 0; col < 15; col++) {
        int k = __builtin_popcount(col), np = P + k - 1;
        if (x >= 16 && k != 1) continue;
        if (np > f(x)) continue;
        if (np < ((x & 1) ? 1 : 0)) continue;
        if (col == 0 && x > 14) continue;
        size_t s = pts.size(); bool ok = true;
        for (int y = 0; y < 4 && ok; y++) if (col >> y & 1) { P2 p{x, y}; for (size_t a = 0; a < pts.size() && ok; a++) for (size_t b = a + 1; b < pts.size() && ok; b++) if (iso(pts[a], pts[b], p)) ok = false; if (ok) pts.push_back(p); }
        if (ok) { cols.push_back(col); dfs(np); cols.pop_back(); }
        pts.resize(s);
    }
}
int main(int argc, char** argv) { K = atoi(argv[1]); dfs(0); printf("K=%d: left ends %lld, types %zu, nodes %lld; non-singleton columns beyond the allowed gap: %lld; rows split into >=3 pieces: %lld; rows split into 2 pieces: %lld\n", K, total, types.size(), nodes, badA, badB, maxPieces2);
    for (auto& q : piecePat) printf("  two pieces %s : %lld\n", q.first.c_str(), q.second);
    if (argc > 2) for (auto& t : types) printf("%6lld  %s\n", t.second, t.first.c_str()); }
