// Exact values T(n,k) for n = 1, 2, ..., N by branch and bound.
//
// The cells are decided column by column. If w columns are still undecided, they contain at most T(w,k) points, and T(w,k) is
// already known from the earlier rounds; this is the bound that cuts the search.
//
// Usage: exact_values <rows k> <largest n> [first n for which all optimal sets are listed] [four-rows]
// With the word "four-rows" (only for k = 4) the values of T(n,4) from Theorem 2 of Paper A are used, and only the sets
// with n + 2 points for even n are listed; this reaches n = 256.
#include <bitset>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;

int rows, columns, cells, best, listFrom;
bool listAll;
vector<int> value;                 // value[n] = T(n,k)
vector<int> chosen, example;
vector<vector<int>> optimal;
long long nodes;

int column(int cell) { return cell / rows; }
int row(int cell) { return cell % rows; }

bool isosceles(int a, int b, int c) {
    long long ax = column(a), ay = row(a), bx = column(b), by = row(b), cx = column(c), cy = row(c);
    if ((bx - ax) * (cy - ay) == (by - ay) * (cx - ax)) return false;
    long long ab = (ax - bx) * (ax - bx) + (ay - by) * (ay - by);
    long long bc = (bx - cx) * (bx - cx) + (by - cy) * (by - cy);
    long long ac = (ax - cx) * (ax - cx) + (ay - cy) * (ay - cy);
    return ab == bc || bc == ac || ab == ac;
}

template <int BITS> struct Solver {
    typedef bitset<BITS> Cells;
    vector<Cells> closes;          // closes[a * cells + b]: cells after b that form a triangle with a and b

    void search(int cell, const Cells& open) {
        nodes++;
        if (cell == cells) {
            if ((int)chosen.size() > best) { best = chosen.size(); optimal.clear(); example = chosen; }
            if (listAll && (int)chosen.size() == best) optimal.push_back(chosen);
            return;
        }
        int x = column(cell), here = 0;
        for (int c = cell; c < (x + 1) * rows; c++) here += open[c];
        int bound = (int)chosen.size() + here + value[columns - x - 1];
        if (listAll ? bound < best : bound <= best) return;
        if (open[cell]) {
            Cells next = open;
            for (int a : chosen) next &= ~closes[a * cells + cell];
            chosen.push_back(cell);
            search(cell + 1, next);
            chosen.pop_back();
        }
        search(cell + 1, open);
    }

    void run() {
        closes.assign((size_t)cells * cells, Cells());
        for (int a = 0; a < cells; a++) for (int b = a + 1; b < cells; b++) for (int c = b + 1; c < cells; c++)
            if (isosceles(a, b, c)) closes[a * cells + b][c] = 1;
        Cells all;
        for (int c = 0; c < cells; c++) all[c] = 1;
        search(0, all);
    }
};

void print(const vector<int>& set) {
    for (int y = rows - 1; y >= 0; y--) {
        string line(columns, '.');
        for (int c : set) if (row(c) == y) line[column(c)] = 'X';
        printf("  %s\n", line.c_str());
    }
    puts("");
}

int main(int argc, char** argv) {
    if (argc < 3) { puts("usage: exact_values <rows> <largest n> [list from] [four-rows]"); return 1; }
    rows = atoi(argv[1]);
    int largest = atoi(argv[2]);
    listFrom = argc > 3 ? atoi(argv[3]) : largest + 1;
    bool fourRows = argc > 4 && !strcmp(argv[4], "four-rows") && rows == 4;
    value.assign(largest + 1, 0);
    for (columns = 1; columns <= largest; columns++) {
        cells = rows * columns;
        listAll = columns >= listFrom;
        bool known = fourRows && columns >= 14;
        int theorem = columns % 2 ? columns + 1 : columns + 2;
        if (known && (columns % 2 || !listAll)) { value[columns] = theorem; continue; }
        best = known ? theorem : value[columns - 1];
        nodes = 0;
        optimal.clear();
        if (cells <= 256) Solver<256>().run();
        else if (cells <= 512) Solver<512>().run();
        else if (cells <= 1024) Solver<1024>().run();
        else { puts("more than 1024 cells"); return 1; }
        value[columns] = best;
        printf("k=%d n=%d T=%d excess=%d nodes=%lld", rows, columns, best, best - columns, nodes);
        if (listAll) printf(" optimal=%zu", optimal.size());
        puts("");
        for (auto& set : optimal) if (!fourRows) print(set);
        fflush(stdout);
    }
}
