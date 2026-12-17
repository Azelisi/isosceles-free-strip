#include <bits/stdc++.h>
using namespace std;

bool iso(int ax, int ay, int bx, int by, int cx, int cy) {
    long long cr = (long long)(bx - ax) * (cy - ay) - (long long)(by - ay) * (cx - ax);
    if (cr == 0) return false;
    long long d1 = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

bool freeNew(const vector<int>& cols, int firstNew) {
    vector<array<int, 3>> P;
    for (int i = 0; i < (int)cols.size(); i++)
        for (int y = 0; y < 3; y++)
            if (cols[i] >> y & 1) P.push_back({i, y, i >= firstNew});
    int m = P.size();
    for (int a = 0; a < m; a++)
        for (int b = a + 1; b < m; b++)
            for (int c = b + 1; c < m; c++)
                if ((P[a][2] || P[b][2] || P[c][2]) && iso(P[a][0], P[a][1], P[b][0], P[b][1], P[c][0], P[c][1]))
                    return false;
    return true;
}

bool isD(int c) { return c == 3 || c == 6; }
int far(int d) { return d == 3 ? 4 : 1; }
int wt(int c) { return isD(c) ? 1 : (c == 0 ? -1 : 0); }
bool allowed(int c) { return (c & 5) != 5; }

bool interiorViol(int l, int c, int r) {
    if (isD(c)) return !((l == 0 && r == far(c)) || (r == 0 && l == far(c)));
    if (c == 0) return (isD(l) + isD(r)) != 1;
    return false;
}
bool leftViol(int c1, int c2) { return !(isD(c1) && c2 == far(c1)); }
bool rightViol(int cl, int cn) { return !(isD(cn) && cl == far(cn)); }

int main() {
    const int WS = 4;
    auto enc = [](const vector<int>& v) { int s = 0; for (int i = 0; i < (int)v.size(); i++) s |= v[i] << (3 * i); return s; };
    auto dec = [](int s) { vector<int> v(WS); for (int i = 0; i < WS; i++) v[i] = (s >> (3 * i)) & 7; return v; };
    const int NS = 1 << (3 * WS), NEG = -1000000;
    vector<int> F(2 * NS, NEG);
    int bestShort[2] = {NEG, NEG};
    for (int code = 0; code < (1 << 15); code++) {
        vector<int> b(5);
        bool ok = true;
        for (int i = 0; i < 5; i++) { b[i] = (code >> (3 * i)) & 7; if (!allowed(b[i])) ok = false; }
        if (!ok || !freeNew(b, 0)) continue;
        bool viol = leftViol(b[0], b[1]);
        for (int i = 1; i <= 3; i++) viol |= interiorViol(b[i - 1], b[i], b[i + 1]);
        for (int i = 0; i + 2 < 5; i++) if (isD(b[i]) && isD(b[i + 2])) viol = true;
        int w = 0;
        for (int c : b) w += wt(c);
        int s = enc({b[1], b[2], b[3], b[4]});
        int f = viol;
        F[f * NS + s] = max(F[f * NS + s], w);
    }
    for (int it = 0;; it++) {
        bool ch = false;
        for (int f = 0; f < 2; f++)
            for (int s = 0; s < NS; s++) {
                int cur = F[f * NS + s];
                if (cur == NEG) continue;
                vector<int> v = dec(s);
                for (int c = 0; c < 8; c++) {
                    if (!allowed(c)) continue;
                    vector<int> win = v; win.push_back(c);
                    if (!freeNew(win, WS)) continue;
                    bool viol = f || interiorViol(v[2], v[3], c) || (isD(v[2]) && isD(c));
                    int ns = enc({v[1], v[2], v[3], c});
                    int nf = viol;
                    int val = cur + wt(c);
                    if (val > F[nf * NS + ns]) { F[nf * NS + ns] = val; ch = true; }
                }
            }
        int mx = *max_element(F.begin(), F.end());
        if (mx > 50) { printf("positive cycle\n"); return 0; }
        if (!ch) { printf("converged after %d rounds\n", it); break; }
    }
    int best[2] = {NEG, NEG};
    for (int f = 0; f < 2; f++)
        for (int s = 0; s < NS; s++) {
            if (F[f * NS + s] == NEG) continue;
            vector<int> v = dec(s);
            int ff = f || rightViol(v[2], v[3]);
            best[ff] = max(best[ff], F[f * NS + s]);
        }
    printf("n>=5, no outer pairs, all triangles of span<=4 forbidden:\n");
    printf("  max (d - e) overall                  = %d\n", max(best[0], best[1]));
    printf("  max (d - e) with structure violated  = %d\n", best[1]);
    printf("  max (d - e) with structure satisfied = %d\n", best[0]);
}
