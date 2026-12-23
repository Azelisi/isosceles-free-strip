// The numbers L_k of Paper B, Proposition 22: the largest number of columns of an isosceles-free word with one point in each
// column, k rows, and neighbouring columns in different rows.
//
// Exhaustive search. Every pair of points closes the later cells that would complete an isosceles triangle.
// Usage: long_blocks <k>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;

const int COLUMNS = 2000, SQUARES = 400;
int k;
vector<int> word, longest;
vector<int> root(SQUARES * SQUARES, -1);              // root[n] = square root of n, or -1
vector<vector<int>> closed;                           // closed[x][y]: number of pairs that close the cell (x,y)
long long nodes, wordsOfMaximalLength;

// The pairs formed by the last point and each earlier point; change = +1 to close cells, -1 to open them again.
void update(int change) {
    int n = word.size() - 1, y = word[n];
    for (int m = 0; m < n; m++) {
        int dx = n - m, dy = y - word[m], square = dx * dx + dy * dy;
        auto close = [&](int x, int z) { if (x > n && x < COLUMNS && dx * (z - word[m]) != (x - m) * dy) closed[x][z] += change; };
        for (int z = 0; z < k; z++) {
            int r = square - (z - y) * (z - y);                       // apex in column n
            if (r > 0 && root[r] > 0) close(n + root[r], z);
            r = square - (z - word[m]) * (z - word[m]);               // apex in column m
            if (r > 0 && root[r] > 0) close(m + root[r], z);
            int t = n * n - m * m + (z - y) * (z - y) - (z - word[m]) * (z - word[m]);
            if (t % (2 * dx) == 0) close(t / (2 * dx), z);            // the new point is the apex
        }
    }
}

void search() {
    nodes++;
    int n = word.size();
    if (n > (int)longest.size()) { longest = word; wordsOfMaximalLength = 0; }
    if (n == (int)longest.size()) wordsOfMaximalLength++;
    if (n >= SQUARES - k) { puts("word too long"); exit(1); }
    for (int y = 0; y < k; y++) if (!closed[n][y] && (n == 0 || word[n - 1] != y)) {
        word.push_back(y);
        update(+1);
        search();
        update(-1);
        word.pop_back();
    }
}

int main(int argc, char** argv) {
    k = atoi(argv[1]);
    for (int i = 0; i < SQUARES; i++) root[i * i] = i;
    closed.assign(COLUMNS, vector<int>(k, 0));
    search();
    printf("k=%d L=%zu words=%lld nodes=%lld example:", k, longest.size(), wordsOfMaximalLength, nodes);
    for (int y : longest) printf(" %d", y);
    puts("");
}
