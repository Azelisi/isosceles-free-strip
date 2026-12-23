// Shared by the programs for six rows (Paper A, Section 8).
//
// A set of points is a word: one letter for each column, and a letter is a bit mask of the occupied rows 0..5.
// In files a letter is written as its rows, e.g. "012" for three points and "-" for an empty column.
// The excess of a word is (number of points) - (number of columns).
// A word is "clean" if its last six columns are the same single point.
#pragma once
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>

const int ROWS = 6, LETTERS = 1 << ROWS, CLEAN = 6;
typedef std::vector<int> Word;

// claimedExcess(m) = T(m,6) - m as stated in the theorem
inline int claimedExcess(int m) {
    static const int small[35] = {0, 5, 4, 5, 4, 4, 4, 4, 4, 3, 4, 5, 5, 4, 4, 3, 4, 5, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 4};
    return m < 35 ? small[m] : 3;
}

inline int points(int letter) { return __builtin_popcount(letter); }
inline int rowOf(int letter) { return __builtin_ctz(letter); }   // for a single point

inline int excess(const Word& w) {
    int e = 0;
    for (int letter : w) e += points(letter) - 1;
    return e;
}

inline bool isClean(const Word& w) {
    if ((int)w.size() < CLEAN || points(w.back()) != 1) return false;
    for (int i = 1; i <= CLEAN; i++) if (w[w.size() - i] != w.back()) return false;
    return true;
}

inline int upsideDown(int letter) {
    int r = 0;
    for (int y = 0; y < ROWS; y++) if (letter >> y & 1) r |= 1 << (ROWS - 1 - y);
    return r;
}
inline Word upsideDown(Word w) { for (int& letter : w) letter = upsideDown(letter); return w; }
inline Word reversed(const Word& w) { return Word(w.rbegin(), w.rend()); }
inline Word dropFirst(const Word& w, int count) { return Word(w.begin() + count, w.end()); }

inline std::string text(int letter) {
    std::string s;
    for (int y = 0; y < ROWS; y++) if (letter >> y & 1) s += char('0' + y);
    return s.empty() ? "-" : s;
}
inline std::string text(const Word& w) {
    std::string s;
    for (int letter : w) s += (s.empty() ? "" : " ") + text(letter);
    return s;
}

inline std::vector<Word> readWords(const char* file) {
    std::ifstream in(file);
    if (!in) { std::cerr << "cannot read " << file << "; run ends_and_transitions first\n"; exit(1); }
    std::vector<Word> words;
    for (std::string line, token; std::getline(in, line);) {
        Word w;
        for (std::istringstream s(line); s >> token;) {
            int letter = 0;
            if (token != "-") for (char c : token) letter |= 1 << (c - '0');
            w.push_back(letter);
        }
        words.push_back(w);
    }
    return words;
}

// A set of words, stored as a tree of their beginnings.
struct Tree {
    struct Node { int child[LETTERS] = {}; bool end = false; };
    std::vector<Node> nodes = std::vector<Node>(1);
    void insert(const Word& w) {
        int v = 0;
        for (int letter : w) {
            if (!nodes[v].child[letter]) { nodes[v].child[letter] = nodes.size(); nodes.push_back(Node()); }
            v = nodes[v].child[letter];
        }
        nodes[v].end = true;
    }
};

// The words from which a set with n + 4 points is composed; the six columns of the run that a word starts with are dropped.
struct Pieces {
    std::vector<Word> ends;            // left ends, up to the first clean column
    Tree transitions[ROWS];            // transitions[r]: from a run in row r to the next clean column, excess unchanged
    Tree rightEnds[ROWS][4];           // rightEnds[r][e]: reversed ends of excess e that begin with a run in row r
    Pieces() : ends(readWords("ends.txt")) {
        for (const Word& w : readWords("transitions.txt"))
            for (const Word& v : {w, upsideDown(w), reversed(w), upsideDown(reversed(w))})
                transitions[rowOf(v[0])].insert(dropFirst(v, CLEAN));
        for (const Word& w : ends) rightEnds[rowOf(w.back())][excess(w)].insert(dropFirst(reversed(w), CLEAN));
    }
};
