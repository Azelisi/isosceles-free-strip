// An independent check of long_blocks: no cells are closed in advance. When a point is added, the program looks for the third
// point of a triangle at the possible places.
// Usage: long_blocks_check <k>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

int k, longest;
long long nodes;
vector<int> row;          // row[x] = row of the point in column x

int squareRoot(int n) {
    if (n < 0) return -1;
    int r = lround(sqrt((double)n));
    return r * r == n ? r : -1;
}
bool collinear(int a, int b, int c) { return (b - a) * (row[c] - row[a]) == (c - a) * (row[b] - row[a]); }

// Is there an isosceles triangle that contains the last point?
bool lastPointBad() {
    int n = row.size() - 1;
    for (int i = 0; i < n; i++) {
        int dx = n - i, dy = row[n] - row[i], square = dx * dx + dy * dy;
        for (int j = max(0, i - k); j < i; j++)                    // apex n: |n - j|^2 = |n - i|^2 needs i - j < k
            if ((n - j) * (n - j) + (row[n] - row[j]) * (row[n] - row[j]) == square && !collinear(j, i, n)) return true;
        for (int y = 0; y < k; y++) {                              // apex i: a third point in row y
            int r = squareRoot(square - (y - row[i]) * (y - row[i]));
            if (r < 0) continue;
            for (int j : {i - r, i + r}) if (j >= 0 && j < n && j != i && row[j] == y && !collinear(i, j, n)) return true;
        }
    }
    return false;
}

void search() {
    nodes++;
    longest = max(longest, (int)row.size());
    for (int y = 0; y < k; y++) if (row.empty() || row.back() != y) {
        row.push_back(y);
        if (!lastPointBad()) search();
        row.pop_back();
    }
}

int main(int argc, char** argv) {
    k = atoi(argv[1]);
    search();
    printf("k=%d L=%d nodes=%lld\n", k, longest, nodes);
}
