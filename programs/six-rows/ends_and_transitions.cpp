// Six rows, Lemmas "six-first" and "six-local" of Paper A.
//
//  ends.txt         all isosceles-free words up to their first clean column c >= 12 such that every beginning of m columns
//                   has an excess between 1 and claimedExcess(m);
//  transitions.txt  all isosceles-free words from a run r^6 to the next clean column whose excess stays between -2 and 4
//                   relative to the run and is 0 at the end (only r = 0, 1, 2; the other rows follow by reflection).
//
// The program also prints the number of transitions for every change of the excess: no change is positive.
#include <map>
#include "board.h"

const int FIRST = 12, LIMIT = 90;
long long nodes;
size_t longest;
std::map<int, long long> count;
std::ofstream file;

void tooLong() { puts("a word reached the length limit"); exit(1); }

void searchEnds(Board& b, int e) {
    nodes++;
    longest = std::max(longest, b.word.size());
    if (b.full()) tooLong();
    for (int letter = 0; letter < LETTERS; letter++) {
        int next = e + points(letter) - 1;
        if (next < 1 || next > claimedExcess(b.word.size() + 1) || !b.push(letter)) continue;
        if ((int)b.word.size() >= FIRST && isClean(b.word)) { count[next]++; file << text(b.word) << "\n"; }
        else searchEnds(b, next);
        b.pop();
    }
}

void searchTransitions(Board& b, int e) {
    nodes++;
    longest = std::max(longest, b.word.size());
    if (b.full()) tooLong();
    for (int letter = 0; letter < LETTERS; letter++) {
        int next = e + points(letter) - 1;
        if (next < -2 || next > 4 || !b.push(letter)) continue;
        if (isClean(b.word)) {
            bool runContinues = (int)b.word.size() == CLEAN + 1;
            if (!runContinues) { count[next]++; if (next == 0) file << text(b.word) << "\n"; }
        } else searchTransitions(b, next);
        b.pop();
    }
}

int main() {
    file.open("ends.txt");
    { Board b(LIMIT); searchEnds(b, 0); }
    file.close();
    long long total = 0;
    for (auto& c : count) { printf("ends with excess %d: %lld\n", c.first, c.second); total += c.second; }
    printf("ends: %lld, nodes: %lld, longest unfinished word: %zu\n", total, nodes, longest);
    fflush(stdout);

    file.open("transitions.txt");
    for (int row = 0; row < ROWS / 2; row++) {
        count.clear(); nodes = 0; longest = 0;
        Board b(LIMIT);
        for (int i = 0; i < CLEAN; i++) b.push(1 << row);
        searchTransitions(b, 0);
        printf("transitions from row %d, by change of the excess:", row);
        for (auto& c : count) printf("  %d: %lld", c.first, c.second);
        printf("\n  nodes: %lld, longest unfinished word: %zu\n", nodes, longest);
        fflush(stdout);
    }
}
