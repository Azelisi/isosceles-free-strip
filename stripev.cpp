#include <bits/stdc++.h>
using namespace std;
typedef bitset<1024> BS;

int R, N, C;
vector<BS> pm;
vector<int> T;
long long nodes;
int best;
vector<int> cur, bestSet;
bool enumerate_all;
vector<vector<int>> sols;
BS colMask[300];

int px(int i) { return i / R; }
int py(int i) { return i % R; }

bool iso(int a, int b, int c) {
    long long ax = px(a), ay = py(a), bx = px(b), by = py(b), cx = px(c), cy = py(c);
    long long cr = (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
    if (cr == 0) return false;
    { static int W = getenv("SPAN") ? atoi(getenv("SPAN")) : 100000; long long mn = min(ax, min(bx, cx)), mx = max(ax, max(bx, cx)); if (mx - mn > W) return false; }
    long long d1 = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long d2 = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long d3 = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return d1 == d2 || d2 == d3 || d1 == d3;
}

int wantB = -1, curB = 0;
bool isB(int i) { return py(i) == 1; }

void dfs(int i, BS avail, int cnt) {
    nodes++;
    if (wantB >= 0) {
        if (curB > wantB) return;
        int rem = 0;
        for (int j = i; j < C; j++) if (isB(j) && avail[j]) rem++;
        if (curB + rem < wantB) return;
    }
    if (i == C) {
        if (cnt > best || (enumerate_all && cnt == best)) {
            if (cnt > best) { best = cnt; sols.clear(); }
            bestSet = cur;
            if (enumerate_all) sols.push_back(cur);
        }
        return;
    }
    int x = px(i);
    int w = N - x - 1;
    int part = 0;
    for (int j = i; j < (x + 1) * R; j++) if (avail[j]) part++;
    int bound = cnt + part + T[w];
    if (enumerate_all ? bound < best : bound <= best) return;
    if (avail[i]) {
        BS na = avail;
        for (int a : cur) na &= ~pm[a * C + i];
        cur.push_back(i);
        if (isB(i)) curB++;
        dfs(i + 1, na, cnt + 1);
        if (isB(i)) curB--;
        cur.pop_back();
    }
    dfs(i + 1, avail, cnt);
}

int main(int argc, char** argv) {
    R = atoi(argv[1]);
    int maxN = atoi(argv[2]);
    int enumFrom = argc > 3 ? atoi(argv[3]) : 1000;
    T.assign(maxN + 1, 0);
    for (N = 1; N <= maxN; N++) {
        if (getenv("EVENONLY") && R == 4 && N >= 14) { int known = (N % 2) ? N + 1 : N + 2;
            if (N % 2 || N < enumFrom) { T[N] = known; continue; } }
        C = R * N;
        pm.assign(C * C, BS());
        for (int a = 0; a < C; a++)
            for (int c = a + 1; c < C; c++)
                for (int d = c + 1; d < C; d++)
                    if (iso(a, c, d)) pm[a * C + c][d] = 1;
        BS all;
        for (int i = 0; i < C; i++) all[i] = 1;
        enumerate_all = N >= enumFrom;
        best = enumerate_all ? T[N - 1] : T[N - 1];
        if (!enumerate_all) best = T[N - 1] - 1 >= 0 ? T[N - 1] : 0;
        nodes = 0;
        sols.clear();
        cur.clear();
        auto t0 = chrono::steady_clock::now();
        if (enumerate_all) {
            int lo = (getenv("EVENONLY") && R == 4 && N >= 14) ? N + 2 : T[N - 1];
            best = lo;
            dfs(0, all, 0);
        } else {
            best = T[N - 1];
            bestSet.clear();
            dfs(0, all, 0);
        }
        T[N] = best;
        if (R == 3 && getenv("BSCAN")) {
            printf("N=%d byB:", N);
            for (int k = 0; k <= N; k++) {
                wantB = k; best = -1; enumerate_all = false; cur.clear(); curB = 0;
                dfs(0, all, 0);
                printf(" b%d=%d", k, best);
                if (best < 0) break;
            }
            printf("\n");
            wantB = -1; best = T[N];
        }
        double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        printf("R=%d N=%d T=%d nodes=%lld time=%.2fs", R, N, T[N], nodes, sec);
        if (enumerate_all) printf(" #opt=%zu", sols.size());
        printf("\n");
        if (enumerate_all) {
            for (auto& s : sols) {
                for (int y = R - 1; y >= 0; y--) {
                    string row(N, '.');
                    for (int i : s) if (py(i) == y) row[px(i)] = 'X';
                    printf("  %s\n", row.c_str());
                }
                printf("\n");
            }
        }
        fflush(stdout);
    }
}
