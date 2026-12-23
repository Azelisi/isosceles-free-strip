// The largest excess |S| - n when only the triangles of type (alpha) are forbidden:
// two points of one row and a point of another row in their midpoint column.
// Usage: alpha_only <rows k> <largest n>.  Exact search, column by column.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

int k, n, best;
vector<int> column;   // chosen columns as bit masks, column[1..x]
vector<int> table;    // table[m] = maximum for m columns
long long nodes;

// Column x = mask is allowed if no triangle has its last point in column x.
bool allowed(int x, int mask) {
    for (int middle = x - 1; 2 * middle - x >= 1; middle--) {
        int base = column[2 * middle - x] & mask;   // rows with both base points
        if (!base) continue;
        bool twoRows = base & (base - 1);
        if (twoRows ? column[middle] : column[middle] & ~base) return false;
    }
    return true;
}

void search(int x, int points) {   // columns 1..x are chosen
    nodes++;
    if (x == n) { best = max(best, points); return; }
    if (points + table[n - x] <= best) return;
    for (int size = k; size >= 0; size--)
        for (int mask = 0; mask < (1 << k); mask++)
            if (__builtin_popcount(mask) == size && allowed(x + 1, mask)) {
                column[x + 1] = mask;
                search(x + 1, points + size);
            }
}

int main(int argc, char** argv) {
    k = atoi(argv[1]);
    int largest = atoi(argv[2]);
    table.assign(largest + 1, 0);
    column.assign(largest + 2, 0);
    for (n = 1; n <= largest; n++) {
        best = table[n - 1];
        table[n] = best + k;
        nodes = 0;
        search(0, 0);
        table[n] = best;
        printf("k=%d n=%d maximum=%d excess=%d nodes=%lld\n", k, n, best, best - n, nodes);
        fflush(stdout);
    }
}
