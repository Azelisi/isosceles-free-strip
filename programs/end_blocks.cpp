// The best excess of a set that consists of a long run in one row and two end blocks of width at most W.
// Usage: end_blocks <rows k> <width W>, k * W <= 64.
//
// A block is a set of points in the W columns next to the run. All triangles inside a block together with its run are tested.
// If the run is long, a triangle that uses points of both blocks is of one of two types:
//   (alpha) two base points in one row, one in each block, at an even distance; the apex is a point of the run;
//   (beta)  a vertical pair in one block and a point of its middle row in the other block.
// So for the other end only the following data ("signature") of a block matter: its rows in the even columns, its rows in the odd
// columns, and the middle rows of its vertical pairs.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
typedef uint64_t Cells;

int k, W, runRow;
struct Point { int x, y; };

bool isosceles(Point a, Point b, Point c) {
    int cross = (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
    if (cross == 0) return false;
    auto d = [](Point p, Point q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); };
    return d(a, b) == d(a, c) || d(b, a) == d(b, c) || d(c, a) == d(c, b);
}

// Cells of a block: cell = k * x + y, where x = 0 is the column next to the run; the run is x = -1, -2, ...
Point cell(int c) { return {c / k, c % k}; }
vector<vector<Cells>> closes;      // closes[c][d]: cells that form a triangle with c and d
vector<Cells> closesWithRun;       // closesWithRun[c]: cells that form a triangle with c and a point of the run
Cells closedByRun;                 // cells that form a triangle with two points of the run
vector<int> maxPoints;             // maxPoints[w]: maximum for w columns without a run

typedef tuple<int, int, int> Signature;
map<Signature, int> blocks;        // signature -> largest excess (only positive excess is stored)
vector<int> chosen;
bool collect;
int best;
long long nodes;

void finish() {
    int excess = (int)chosen.size() - W;
    if (!collect) { best = max(best, (int)chosen.size()); return; }
    if (excess <= 0) return;
    int rows[2] = {0, 0}, middle = 0;
    for (int c : chosen) rows[(c / k) % 2] |= 1 << (c % k);
    for (int c : chosen) for (int d : chosen) if (c < d && c / k == d / k && (d - c) % 2 == 0) middle |= 1 << ((c % k + d % k) / 2);
    int& e = blocks[{rows[0], rows[1], middle}];
    e = max(e, excess);
}

void search(int c, Cells open) {   // cells below c are decided; open: cells that may still be used
    nodes++;
    if (c == k * W) { finish(); return; }
    int x = c / k, here = 0;
    for (int d = c; d < k * (x + 1); d++) here += open >> d & 1;
    int bound = (int)chosen.size() + here + maxPoints[W - x - 1];
    if (collect ? bound <= W : bound <= best) return;
    if (open >> c & 1) {
        Cells next = open;
        for (int d : chosen) next &= ~closes[d][c];
        if (collect) next &= ~closesWithRun[c];
        chosen.push_back(c);
        search(c + 1, next);
        chosen.pop_back();
    }
    search(c + 1, open & ~(Cells(1) << c));
}

int main(int argc, char** argv) {
    k = atoi(argv[1]);
    int width = atoi(argv[2]), N = k * width, length = 2 * width + (k - 1) * (k - 1) + 2;
    closes.assign(N, vector<Cells>(N, 0));
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) for (int c = 0; c < N; c++)
        if (isosceles(cell(a), cell(b), cell(c))) closes[a][b] |= Cells(1) << c;
    maxPoints.assign(width + 1, 0);
    for (W = 1; W <= width; W++) {
        best = maxPoints[W - 1];
        search(0, ~Cells(0));
        maxPoints[W] = best;
    }
    W = width;
    collect = true;
    int overall = 0;
    for (runRow = 0; 2 * runRow < k; runRow++) {   // the other rows follow by reflection
        closesWithRun.assign(N, 0);
        closedByRun = 0;
        for (int a = 0; a < N; a++) for (int i = 1; i <= length; i++) {
            Point p = {-i, runRow};
            for (int b = 0; b < N; b++) if (isosceles(cell(a), cell(b), p)) closesWithRun[a] |= Cells(1) << b;
            for (int j = 1; j < i; j++) if (isosceles(cell(a), p, {-j, runRow})) closedByRun |= Cells(1) << a;
        }
        blocks.clear();
        nodes = 0;
        search(0, ~closedByRun);
        int one = 0, two = 0;
        for (auto& b : blocks) one = max(one, b.second);
        two = one;
        int others = ((1 << k) - 1) & ~(1 << runRow);
        for (auto& a : blocks) for (auto& b : blocks) {
            if (a.second + b.second <= two) continue;
            auto [a0, a1, am] = a.first;
            auto [b0, b1, bm] = b.first;
            if ((am & (b0 | b1)) || (bm & (a0 | a1))) continue;
            bool even = !(((a0 & b0) | (a1 & b1)) & others), odd = !(((a0 & b1) | (a1 & b0)) & others);
            if (even || odd) two = a.second + b.second;
        }
        overall = max(overall, two);
        printf("k=%d W=%d run in row %d: one end %d, two ends %d (%zu signatures, %lld nodes)\n", k, W, runRow, one, two, blocks.size(), nodes);
        fflush(stdout);
    }
    printf("k=%d W=%d: best excess %d\n", k, W, overall);
}
