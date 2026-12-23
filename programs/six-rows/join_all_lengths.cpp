// Six rows, the upper bound for all n at once (Paper A, proof of the theorem for n >= 76).
//
// A set with n + 4 points is composed of a left end, runs, transitions between runs, and a reversed right end. The program
// adds these pieces from left to right. A run with at most 25 columns is written out; a longer run has 26 + 2t or 27 + 2t
// columns with a variable t >= 0. Three kinds of triangles are tested:
//   local    all triangles inside 26 consecutive columns;
//   (beta)   a vertical pair and a point in its middle row, at any distance;
//   (alpha)  two points of one row and a point of another row in their midpoint column, at any distance: these give
//            linear inequalities for the variables, and a branch ends when the inequalities have no solution.
// By the lemma on long triangles there are no others.
//
// Usage: join_all_lengths [smallest n], default 35. With 1 it finds the sets with n + 4 points for small n (a control).
#include <algorithm>
#include <array>
#include <map>
#include <numeric>
#include "six_rows.h"

const int WINDOW = 26, VARIABLES = 8;
int smallest = 35;

// ---------- linear forms c + a1 t1 + a2 t2 + ... in the variables t_i >= 0 ----------
struct Linear {
    long long c = 0;
    std::array<long long, VARIABLES> a{};
    Linear(long long constant = 0) : c(constant) {}
    bool constant() const { return std::all_of(a.begin(), a.end(), [](long long v) { return v == 0; }); }
};
Linear operator+(Linear p, const Linear& q) { p.c += q.c; for (int i = 0; i < VARIABLES; i++) p.a[i] += q.a[i]; return p; }
Linear operator-(Linear p, const Linear& q) { p.c -= q.c; for (int i = 0; i < VARIABLES; i++) p.a[i] -= q.a[i]; return p; }
long long floorDiv(long long p, long long q) { return p >= 0 ? p / q : -((-p + q - 1) / q); }
// All coefficients of positions are even, so half a sum of two positions is rounded in its constant only.
Linear half(Linear p, bool up) {
    p.c = floorDiv(p.c + (up ? 1 : 0), 2);
    for (auto& v : p.a) { if (v % 2) { puts("odd coefficient"); exit(1); } v /= 2; }
    return p;
}

// Is there a solution t >= 0 of all inequalities p >= 0? Fourier-Motzkin elimination, with rounding of the constants.
// The answer "no" is always correct; "yes" may be wrong for integers, which can only add branches.
bool solvable(std::vector<Linear> system, int variables) {
    for (int i = 0; i < variables; i++) { Linear t; t.a[i] = 1; system.push_back(t); }
    auto simplify = [](Linear& p) {
        long long g = 0;
        for (long long v : p.a) g = std::gcd(g, v);
        if (g > 1) { for (auto& v : p.a) v /= g; p.c = floorDiv(p.c, g); }
    };
    auto key = [](const Linear& p) { return std::make_pair(p.a, p.c); };
    for (int i = 0; i < variables; i++) {
        std::vector<Linear> lower, upper, rest;
        for (Linear& p : system) { simplify(p); (p.a[i] > 0 ? lower : p.a[i] < 0 ? upper : rest).push_back(p); }
        for (const Linear& p : lower) for (const Linear& q : upper) {
            Linear s;
            s.c = p.c * -q.a[i] + q.c * p.a[i];
            for (int j = 0; j < VARIABLES; j++) s.a[j] = p.a[j] * -q.a[i] + q.a[j] * p.a[i];
            simplify(s);
            rest.push_back(s);
        }
        std::sort(rest.begin(), rest.end(), [&](const Linear& p, const Linear& q) { return key(p) < key(q); });
        rest.erase(std::unique(rest.begin(), rest.end(), [&](const Linear& p, const Linear& q) { return key(p) == key(q); }), rest.end());
        system = rest;
    }
    return std::all_of(system.begin(), system.end(), [](const Linear& p) { return p.c >= 0; });
}

// ---------- partial sets ----------
typedef std::vector<Linear> Either;                       // at least one of the inequalities p >= 0 holds
struct Segment { int row; Linear first, last; };          // consecutive points of one row

struct Partial {
    std::vector<Segment> segments;
    std::vector<Either> conditions;
    Word window;                                          // the last columns (a long run counts as 26 or 27 columns)
    int usedRows = 0, middleRows = 0;                     // rows with points; middle rows of vertical pairs
    int variables = 0;
    Linear length;                                        // number of columns so far
    std::string description;
};

bool solvable(const Partial& s, std::vector<Linear>& chosen, size_t i) {
    if (!solvable(chosen, s.variables)) return false;
    if (i == s.conditions.size()) return true;
    for (const Linear& p : s.conditions[i]) {
        chosen.push_back(p);
        bool ok = solvable(s, chosen, i + 1);
        chosen.pop_back();
        if (ok) return true;
    }
    return false;
}
bool solvable(const Partial& s) { std::vector<Linear> chosen; return solvable(s, chosen, 0); }

// Adds a condition; false if it can never hold.
bool require(Partial& s, const Either& options) {
    Either open;
    for (const Linear& p : options) {
        bool nonNegative = std::all_of(p.a.begin(), p.a.end(), [](long long v) { return v >= 0; });
        bool nonPositive = std::all_of(p.a.begin(), p.a.end(), [](long long v) { return v <= 0; });
        if (nonNegative && p.c >= 0) return true;
        if (!(nonPositive && p.c < 0)) open.push_back(p);
    }
    if (open.empty()) return false;
    s.conditions.push_back(open);
    return true;
}

bool isosceles(int ax, int ay, int bx, int by, int cx, int cy) {
    if ((bx - ax) * (cy - ay) == (by - ay) * (cx - ax)) return false;
    auto d = [](int x, int y) { return x * x + y * y; };
    int ab = d(ax - bx, ay - by), bc = d(bx - cx, by - cy), ac = d(ax - cx, ay - cy);
    return ab == bc || bc == ac || ab == ac;
}

// Triangles inside 26 consecutive columns that contain a point of the last column.
bool localOK(const Word& w) {
    int x = w.size() - 1, from = std::max(0, x - WINDOW + 1);
    std::vector<std::pair<int, int>> p;
    for (int z = from; z <= x; z++) for (int y = 0; y < ROWS; y++) if (w[z] >> y & 1) p.push_back({z, y});
    for (size_t k = 0; k < p.size(); k++) if (p[k].first == x)
        for (size_t i = 0; i < k; i++) for (size_t j = i + 1; j < k; j++)
            if (isosceles(p[i].first, p[i].second, p[j].first, p[j].second, x, p[k].second)) return false;
    return true;
}

// Triangles of type (alpha) with one base point in the new segment and the other in an earlier one.
bool alphaOK(Partial& s, const Segment& added) {
    auto single = [](const Segment& g) { Linear d = g.last - g.first; return d.constant() && d.c == 0; };
    std::vector<Segment> earlier = s.segments;
    for (const Segment& base : earlier) if (base.row == added.row) {
        Linear low = base.first + added.first, high = base.last + added.last;
        if (single(base) && single(added) && low.c % 2 != 0) continue;     // no midpoint column
        Linear first = half(low, true), last = half(high, false);          // the midpoints are the columns first..last
        for (const Segment& apex : earlier) if (apex.row != added.row)
            if (!require(s, {first - apex.last - 1, apex.first - last - 1})) return false;
    }
    return true;
}

bool betaOK(Partial& s, int letter) {
    int middle = 0;
    for (int a = 0; a < ROWS; a++) for (int b = a + 2; b < ROWS; b += 2) if ((letter >> a & 1) && (letter >> b & 1)) middle |= 1 << ((a + b) / 2);
    if ((letter & s.middleRows) || (middle & s.usedRows)) return false;
    s.usedRows |= letter;
    s.middleRows |= middle;
    return true;
}

// Appends one column; false if a triangle appears.
bool addColumn(Partial& s, int letter) {
    size_t before = s.conditions.size();
    s.window.push_back(letter);
    if (!localOK(s.window) || !betaOK(s, letter)) return false;
    std::vector<Segment> added;
    for (int y = 0; y < ROWS; y++) if (letter >> y & 1) added.push_back({y, s.length, s.length});
    for (const Segment& g : added) if (!alphaOK(s, g)) return false;
    for (const Segment& g : added) {
        bool extended = false;
        for (Segment& h : s.segments) {
            Linear gap = g.first - h.last;
            if (h.row == g.row && gap.constant() && gap.c == 1) { h.last = g.last; extended = true; }
        }
        if (!extended) s.segments.push_back(g);
    }
    s.length = s.length + 1;
    s.description += " " + text(letter);
    return s.conditions.size() == before || solvable(s);
}

// Appends a run with base + 2t columns, t >= 0 a new variable.
bool addLongRun(Partial& s, int row, int base) {
    if (s.variables == VARIABLES) { puts("too many variables"); exit(1); }
    size_t before = s.conditions.size();
    for (int i = 0; i < base; i++) { s.window.push_back(1 << row); if (!localOK(s.window)) return false; }
    if (!betaOK(s, 1 << row)) return false;
    Segment run = {row, s.length, s.length + (base - 1)};
    run.last.a[s.variables++] = 2;
    if (!alphaOK(s, run)) return false;
    s.segments.push_back(run);
    s.length = run.last + 1;
    s.description += " " + text(1 << row) + "^(" + std::to_string(base) + "+2t)";
    return s.conditions.size() == before || solvable(s);
}

// ---------- the search ----------
Pieces pieces;
int leftExcess;                       // excess of the left end; the right end has at most this excess
long long nodes, longRunSets;
int mostVariables;
std::map<int, long long> found;       // n -> number of sets with n + 4 points

const int LONG = 1000;                // "length" of a run that is already symbolic
void atRun(const Partial& s, int row, int runLength, int e);

void complete(Partial s) {
    if (!require(s, {s.length - smallest}) || !solvable(s)) return;
    if (s.length.constant()) found[s.length.c]++;
    else { longRunSets++; printf("FOUND a set with a long run:%s\n", s.description.c_str()); }
}

void addRightEnd(const Tree& tree, int v, const Partial& s) {
    nodes++;
    if (tree.nodes[v].end) complete(s);
    for (int letter = 0; letter < LETTERS; letter++) if (int child = tree.nodes[v].child[letter]) {
        Partial next = s;
        if (addColumn(next, letter)) addRightEnd(tree, child, next);
    }
}

void addLongRuns(const Partial& s, int row, int e) {
    for (int base : {WINDOW, WINDOW + 1}) {
        Partial next = s;
        if (addLongRun(next, row, base)) { mostVariables = std::max(mostVariables, next.variables); atRun(next, row, LONG, e); }
    }
}

// Does the word at node v end with a run of this letter, starting now?
bool endsWithRun(const Tree& tree, int v, int letter) {
    while ((v = tree.nodes[v].child[letter])) if (tree.nodes[v].end) return true;
    return false;
}

// Follows the words of a tree. The run at the end of a word may be replaced by a long run.
void follow(const Tree& tree, int v, int previous, int repeated, const Partial& s, int e) {
    nodes++;
    if (tree.nodes[v].end) { atRun(s, rowOf(previous), repeated, e); return; }
    for (int letter = 0; letter < LETTERS; letter++) if (int child = tree.nodes[v].child[letter]) {
        if (points(letter) == 1 && letter != previous && endsWithRun(tree, v, letter)) addLongRuns(s, rowOf(letter), e);
        Partial next = s;
        if (addColumn(next, letter)) follow(tree, child, letter, letter == previous ? repeated + 1 : 1, next, e);
    }
}

// Any transition whose excess stays between -1 and 5.
void anyTransition(int row, int previous, int repeated, const Partial& s, int e, int depth) {
    nodes++;
    if (depth > 80) { puts("a transition is too long"); exit(1); }
    for (int letter = 0; letter < LETTERS; letter++) {
        int next = e + points(letter) - 1, count = letter == previous ? repeated + 1 : 1;
        if (next < -1 || next > 5 || (depth == 0 && letter == 1 << row)) continue;
        if (points(letter) == 1 && letter != previous) addLongRuns(s, rowOf(letter), next);
        Partial t = s;
        if (!addColumn(t, letter)) continue;
        if (points(letter) == 1 && count >= CLEAN) atRun(t, rowOf(letter), count, next);
        else anyTransition(row, letter, count, t, next, depth + 1);
    }
}

// The set so far ends with a run and has excess e: finish, change to another run, or make the run longer.
void atRun(const Partial& s, int row, int runLength, int e) {
    if (e < 1 || e > 3) return;
    nodes++;
    if (4 - e <= leftExcess) addRightEnd(pieces.rightEnds[row][4 - e], 0, s);
    if (leftExcess == 2) follow(pieces.transitions[row], 0, 1 << row, runLength, s, e);
    else anyTransition(row, 1 << row, runLength, s, e, 0);
    if (runLength < WINDOW - 1) {
        Partial next = s;
        if (addColumn(next, 1 << row)) atRun(next, row, runLength + 1, e);
    }
}

int main(int argc, char** argv) {
    if (argc > 1) smallest = atoi(argv[1]);
    for (leftExcess = 2; leftExcess <= 3; leftExcess++) {
        Tree left;
        for (const Word& w : pieces.ends) if (excess(w) == leftExcess && rowOf(w.back()) < ROWS / 2) left.insert(w);   // up to reflection
        nodes = longRunSets = mostVariables = 0;
        found.clear();
        follow(left, 0, 0, 0, Partial(), leftExcess);
        printf("left end with excess %d: %lld nodes, at most %d long runs, sets with n+4 points, n >= %d:", leftExcess, nodes, mostVariables, smallest);
        for (auto& f : found) printf("  n=%d: %lld", f.first, f.second);
        if (found.empty() && !longRunSets) printf(" none");
        puts("");
        fflush(stdout);
    }
}
