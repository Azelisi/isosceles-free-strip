#include <bits/stdc++.h>
using namespace std;
const int WN = 20, DMAX = 16;
vector<int> cat(vector<vector<int>> parts) { vector<int> v; for (auto& p : parts) v.insert(v.end(), p.begin(), p.end()); return v; }
vector<int> run(int r, int a) { return vector<int>(a, 1 << r); }
vector<int> refl(vector<int> X) { for (int& c : X) { int d = 0; for (int y = 0; y < 4; y++) if (c >> y & 1) d |= 1 << (3 - y); c = d; } return X; }
string sig(const vector<int>& X) {
    int l = X.size(); string s;
    for (int i = l - WN; i < l; i++) s += char('a' + X[i]);
    s += '|';
    int pres = 0, vp = 0;
    for (int i = 0; i < l - WN; i++) { pres |= X[i]; if ((X[i] & 5) == 5) vp |= 2; if ((X[i] & 10) == 10) vp |= 4; }
    s += char('a' + pres); s += char('a' + vp); s += '|';
    for (int d = 2; d <= DMAX; d++) for (int y = 0; y < 4; y++) {
        int x2 = l + d; bool k = false;
        for (int x1 = 1; x1 <= l - WN && !k; x1++) if ((X[x1 - 1] >> y & 1) && ((x1 + x2) % 2 == 0)) { int m = (x1 + x2) / 2; if (m <= l && (X[m - 1] & ~(1 << y))) k = true; }
        s += k ? '1' : '0';
    }
    return s;
}
int main(int argc, char** argv) {
    int LBASE = atoi(argv[1]), LTOP = atoi(argv[2]);
    set<string> base; map<string, string> firstNew; long long cnt = 0, miss = 0;
    for (int l = 22; l <= LTOP; l += 2) {
        int m = l - 2;
        vector<vector<int>> fam = { cat({{6}, run(0, m), {6}}), cat({{9}, run(1, m), {9}}), cat({{3}, run(2, m), {3}}), cat({{3}, run(2, m), {9}}) };
        for (int b = 4; b <= 8; b++) if (m - b >= 4) fam.push_back(cat({{3}, run(2, m - b), run(3, b), {3}}));
        for (int a = 3; a <= m - 3; a++) fam.push_back(cat({{9}, run(1, a), run(2, m - a), {9}}));
        for (auto& X : fam) { auto R = X; reverse(R.begin(), R.end());
            for (auto& V : {X, R, refl(X), refl(R)}) { string s = sig(V); cnt++;
                if (l <= LBASE) base.insert(s); else if (!base.count(s)) { miss++; if (firstNew.size() < 5) firstNew[s] = to_string(l); } } }
    }
    printf("signatures for l<=%d: %zu; checked %lld blocks up to %d, new signatures: %lld\n", LBASE, base.size(), cnt, LTOP, miss);
    for (auto& p : firstNew) printf("  new at l=%s: %s\n", p.second.c_str(), p.first.c_str());
}
