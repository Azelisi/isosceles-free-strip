// Tests explicit sets for isosceles triangles by looking at all triples.
//   Paper A, Section 8: the two counterexamples to Wu's Conjecture 1, and the sets that show T(n,6) >= n + 3 for 20 <= n <= 400.
//   Paper B, Section 6.1: the sets with a large excess (points at prime heights in the first and the last column).
#include <algorithm>
#include <cstdio>
#include <string>
#include <vector>
using namespace std;

struct Point { int x, y; };
typedef vector<Point> Set;

// The number of isosceles triangles of positive area, counted by their apex.
long long triangles(const Set& s) {
    long long count = 0;
    vector<pair<long long, int>> byDistance(s.size());
    for (const Point& a : s) {
        for (size_t i = 0; i < s.size(); i++) {
            long long dx = s[i].x - a.x, dy = s[i].y - a.y;
            byDistance[i] = {dx * dx + dy * dy, (int)i};
        }
        sort(byDistance.begin(), byDistance.end());
        for (size_t i = 0; i < s.size(); i++)
            for (size_t j = i + 1; j < s.size() && byDistance[j].first == byDistance[i].first; j++) {
                Point b = s[byDistance[i].second], c = s[byDistance[j].second];
                count += (long long)(b.x - a.x) * (c.y - a.y) != (long long)(c.x - a.x) * (b.y - a.y);
            }
    }
    return count;
}

Set picture(const vector<string>& lines) {
    Set s;
    for (size_t i = 0; i < lines.size(); i++) for (size_t x = 0; x < lines[i].size(); x++)
        if (lines[i][x] == 'X') s.push_back({(int)x, (int)(lines.size() - 1 - i)});
    return s;
}

Set sixRows(int n) {   // columns 0..n-1, rows 0..5
    Set s = n % 2 ? Set{{0, 0}, {0, 1}, {1, 2}, {n - 1, 2}, {1, 5}, {n - 1, 5}} : Set{{0, 0}, {0, 1}, {0, 2}, {n - 1, 2}, {n - 1, 5}};
    if (n % 2) for (int x = 2; x <= n - 2; x++) s.push_back({x, x <= 4 ? 4 : 3});
    else for (int x = 1; x <= n - 2; x++) s.push_back({x, x <= 8 ? 3 : 4});
    return s;
}

bool isPrime(int p) {
    for (int q = 2; q * q <= p; q++) if (p % q == 0) return false;
    return p > 1;
}
vector<int> primesNear(int top) {   // odd primes in (top / sqrt 2, top]
    vector<int> primes;
    for (int p = 3; p <= top; p++) if (isPrime(p) && 2 * p * p > top * top) primes.push_back(p);
    return primes;
}

bool failed = false;
void report(const char* name, int n, int k, const Set& s) {
    long long bad = triangles(s);
    printf("%s: n=%d k=%d points=%zu excess=%d triangles=%lld\n", name, n, k, s.size(), (int)s.size() - n, bad);
    failed |= bad > 0;
}

int main() {
    report("counterexample", 12, 6, picture({"X..........X", "X..........X", "............", "X..........X", "X........X.X", ".XXXXXXX.X.."}));
    report("counterexample", 17, 6, picture({"X...............X", "X...............X", ".................", "X...............X", "X...............X", ".XXXXXXX.XXXXXXX."}));

    int good = 0;
    for (int n = 20; n <= 400; n++) good += triangles(sixRows(n)) == 0 && (int)sixRows(n).size() == n + 3;
    printf("six rows, n + 3 points: %d of 381 lengths 20..400 are correct\n", good);
    failed |= good != 381;

    // One end: points at the heights p in column 0; then one point per column, in row 0 before column c and in row 1 from c on.
    for (int top : {13, 17, 23, 31, 43, 53, 71}) {
        vector<int> primes = primesNear(top);
        int high = primes.back(), low = primes.front();
        for (int c : {high * high / 2 + 1, low * low}) {
            int n = 3 * high * high / 2 + 50;
            Set s;
            for (int p : primes) s.push_back({0, p});
            for (int x = 1; x < n; x++) s.push_back({x, x < c ? 0 : 1});
            report("one end", n, high + 1, s);
        }
    }

    // Two ends: the same at the right end, with heights q + 2 below the heights p, and with row 2 near the end.
    for (int top : {23, 31, 43, 53, 61}) {
        vector<int> left = primesNear(top);
        int below = left.front() - 3;
        while (!isPrime(below)) below--;
        vector<int> right = primesNear(below);
        int high = left.back(), c = high * high / 2 + 1, d = below * below / 2 + 1;
        for (int parity : {0, 1}) {
            int n = 2 * (c + d) + top * top / 2 + parity;
            Set s;
            for (int p : left) s.push_back({0, p});
            for (int q : right) s.push_back({n - 1, q + 2});
            for (int x = 1; x < n - 1; x++) s.push_back({x, x < c ? 0 : n - 1 - x < d ? 2 : 1});
            report("two ends", n, high + 1, s);
        }
    }
    puts(failed ? "FAILED" : "all sets are isosceles-free");
    return failed;
}
