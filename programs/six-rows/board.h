// A word that is built from left to right and stays isosceles-free. Every pair of points closes the later cells that would
// complete an isosceles triangle, so a new column only has to avoid closed cells.
#pragma once
#include <cmath>
#include <cstring>
#include "six_rows.h"

class Board {
    static const int MAX = 400;
    struct Closed {
        unsigned char column[MAX];   // closed rows of each later column
        unsigned char always;        // rows that are closed in every later column (middle rows of vertical pairs)
        unsigned char used;          // rows that contain a point
    } closed[MAX];                   // closed[x]: the state before column x is chosen
    int length;                      // columns 0 .. length - 1 may be used
    static int root(int n) {         // the square root of n, or -1
        if (n < 0) return -1;
        int r = std::lround(std::sqrt((double)n));
        return r * r == n ? r : -1;
    }
    std::vector<int> roots;
    int squareRoot(int n) const { return n < 0 ? -1 : n < (int)roots.size() ? roots[n] : root(n); }

    // Points (x1,y1) and (x2,y2) with x1 <= x2: close the cells in columns after x2.
    void closePair(Closed& c, int x1, int y1, int x2, int y2) {
        int dx = x2 - x1, dy = y2 - y1, square = dx * dx + dy * dy;
        auto close = [&](int x, int y) {
            if (x > x2 && x < length && dx * (y - y1) != (x - x1) * dy) c.column[x] |= 1 << y;
        };
        for (int y = 0; y < ROWS; y++) {
            int r = squareRoot(square - (y - y1) * (y - y1));      // apex (x1,y1)
            if (r > 0) close(x1 + r, y);
            r = squareRoot(square - (y - y2) * (y - y2));          // apex (x2,y2)
            if (r > 0) close(x2 + r, y);
            if (dx > 0) {                                          // the new point is the apex
                int t = x2 * x2 - x1 * x1 + (y - y2) * (y - y2) - (y - y1) * (y - y1);
                if (t % (2 * dx) == 0) close(t / (2 * dx), y);
            }
        }
        if (dx == 0 && dy % 2 == 0) c.always |= 1 << ((y1 + y2) / 2);
    }

    // Two points of the new column and one earlier point.
    bool verticalPairOK(const Closed& c, int x, int a, int b) const {
        if ((a + b) % 2 == 0 && (c.used >> ((a + b) / 2) & 1)) return false;
        for (int z = std::max(0, x - ROWS); z < x; z++) for (int y = 0; y < ROWS; y++) if (word[z] >> y & 1) {
            int side = (b - a) * (b - a), toA = (x - z) * (x - z) + (y - a) * (y - a), toB = (x - z) * (x - z) + (y - b) * (y - b);
            if (side == toA || side == toB) return false;          // equal distances to a and b: covered by c.used
        }
        return true;
    }

public:
    Word word;
    explicit Board(int length_) : length(length_), roots(200000) {
        if (length > MAX) { puts("increase Board::MAX"); exit(1); }
        for (size_t n = 0; n < roots.size(); n++) roots[n] = root(n);
        std::memset(closed, 0, sizeof closed);
    }
    // Appends a column if the word stays isosceles-free.
    bool push(int letter) {
        int x = word.size();
        const Closed& now = closed[x];
        if (letter & (now.column[x] | now.always)) return false;
        for (int a = 0; a < ROWS; a++) for (int b = a + 1; b < ROWS; b++)
            if ((letter >> a & 1) && (letter >> b & 1) && !verticalPairOK(now, x, a, b)) return false;
        Closed& next = closed[x + 1];
        next.always = now.always;
        next.used = now.used | letter;
        std::memcpy(next.column + x + 1, now.column + x + 1, length - x - 1);
        for (int b = 0; b < ROWS; b++) if (letter >> b & 1) {
            for (int a = 0; a < b; a++) if (letter >> a & 1) closePair(next, x, a, x, b);
            for (int z = 0; z < x; z++) for (int rest = word[z]; rest; rest &= rest - 1) closePair(next, z, __builtin_ctz(rest), x, b);
        }
        word.push_back(letter);
        return true;
    }
    void pop() { word.pop_back(); }
    bool full() const { return (int)word.size() >= length; }
};
