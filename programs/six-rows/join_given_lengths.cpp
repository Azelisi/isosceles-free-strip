// Six rows, a control for join_all_lengths: the same pieces are joined with explicit run lengths, and every column is tested
// against all earlier points (board.h), without linear inequalities.
//
// Usage: join_given_lengths <largest n>
#include <map>
#include "board.h"

Pieces pieces;
int leftExcess;
long long nodes;
std::map<int, long long> found;

void atRun(Board& b, int row, int e);

void addRightEnd(const Tree& tree, int v, Board& b) {
    if (tree.nodes[v].end) found[b.word.size()]++;
    if (b.full()) return;
    for (int letter = 0; letter < LETTERS; letter++) if (int child = tree.nodes[v].child[letter])
        if (b.push(letter)) { nodes++; addRightEnd(tree, child, b); b.pop(); }
}

void addTransition(const Tree& tree, int v, Board& b, int e) {
    if (tree.nodes[v].end) { atRun(b, rowOf(b.word.back()), e); return; }
    if (b.full()) return;
    for (int letter = 0; letter < LETTERS; letter++) if (int child = tree.nodes[v].child[letter])
        if (b.push(letter)) { nodes++; addTransition(tree, child, b, e); b.pop(); }
}

void anyTransition(int row, Board& b, int e, bool first) {
    if (b.full()) return;
    for (int letter = 0; letter < LETTERS; letter++) {
        int next = e + points(letter) - 1;
        if (next < -1 || next > 5 || (first && letter == 1 << row) || !b.push(letter)) continue;
        nodes++;
        if (isClean(b.word)) atRun(b, rowOf(letter), next); else anyTransition(row, b, next, false);
        b.pop();
    }
}

void atRun(Board& b, int row, int e) {
    if (e < 1 || e > 3) return;
    if (4 - e <= leftExcess) addRightEnd(pieces.rightEnds[row][4 - e], 0, b);
    if (leftExcess == 2) addTransition(pieces.transitions[row], 0, b, e); else anyTransition(row, b, e, true);
    if (!b.full() && b.push(1 << row)) { nodes++; atRun(b, row, e); b.pop(); }
}

int main(int argc, char** argv) {
    int largest = argc > 1 ? atoi(argv[1]) : 120;
    for (leftExcess = 2; leftExcess <= 3; leftExcess++) {
        nodes = 0;
        found.clear();
        for (const Word& w : pieces.ends) if (excess(w) == leftExcess && rowOf(w.back()) < ROWS / 2) {
            Board b(largest);
            for (int letter : w) if (!b.push(letter)) { puts("an end contains a triangle"); return 1; }
            atRun(b, rowOf(w.back()), leftExcess);
        }
        printf("left end with excess %d: %lld nodes, sets with n+4 points, n <= %d:", leftExcess, nodes, largest);
        for (auto& f : found) printf("  n=%d: %lld", f.first, f.second);
        puts("");
        fflush(stdout);
    }
}
