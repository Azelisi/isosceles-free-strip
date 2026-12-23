// Six rows, an independent check of ends_and_transitions. Nothing is shared with that program except the output format:
// no cells are closed in advance, and each new point is tested against all pairs of earlier points.
// Compares the words with ends.txt and transitions.txt, line by line in any order.
//
// Usage: check_ends_and_transitions ends | transitions
#include <algorithm>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;

struct Point { int x, y; };
vector<Point> set_;
vector<string> letters, words;
map<int, long long> count_;
long long nodes;
bool endsMode;
int row;

int upperExcess(int m) {
    const vector<int> v = {5,4,5,4,4,4,4,4,3,4,5,5,4,4,3,4,5, 4,3,4,3,3,3,4,3,4,3,3,3,3,3,3,3,4};   // the table in the theorem
    return m <= 34 ? v[m - 1] : 3;
}

bool completesTriangle(Point c) {
    auto square = [](Point p, Point q) { return (p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y); };
    for (size_t i = set_.size(); i-- > 0;) for (size_t j = i; j-- > 0;) {
        Point a = set_[i], b = set_[j];
        int ab = square(a, b), ac = square(a, c), bc = square(b, c);
        if ((ab == ac || ab == bc || ac == bc) && (a.x - c.x) * (b.y - c.y) != (b.x - c.x) * (a.y - c.y)) return true;
    }
    return false;
}

void nextColumn(int excess);

void finishColumn(const string& letter, int excess) {
    int n = letters.size() + 1;
    if (endsMode ? excess < 1 || excess > upperExcess(n) : excess < -2 || excess > 4) return;
    letters.push_back(letter.empty() ? "-" : letter);
    bool clean = letter.size() == 1 && n >= 6 && all_of(letters.end() - 6, letters.end(), [&](const string& s) { return s == letter; });
    if (clean && (!endsMode || n >= 12)) {
        if (endsMode || n > 7) {
            count_[excess]++;
            string w;
            for (auto& s : letters) w += (w.empty() ? "" : " ") + s;
            if (endsMode || excess == 0) words.push_back(w);
        }
    } else nextColumn(excess);
    letters.pop_back();
}

// Chooses the points of the next column, row by row.
void choose(int y, const string& letter, int excess) {
    if (y == 6) { finishColumn(letter, excess - 1); return; }
    choose(y + 1, letter, excess);
    Point p{(int)letters.size(), y};
    if (completesTriangle(p)) return;
    set_.push_back(p);
    choose(y + 1, letter + char('0' + y), excess + 1);
    set_.pop_back();
}

void nextColumn(int excess) { nodes++; choose(0, "", excess); }

int main(int argc, char** argv) {
    endsMode = argc > 1 && string(argv[1]) == "ends";
    if (endsMode) nextColumn(0);
    else for (row = 0; row < 3; row++) {
        set_.clear(); letters.clear();
        for (int x = 0; x < 6; x++) { set_.push_back({x, row}); letters.push_back(string(1, char('0' + row))); }
        nextColumn(0);
    }
    vector<string> file;
    ifstream in(endsMode ? "ends.txt" : "transitions.txt");
    for (string line; getline(in, line);) file.push_back(line);
    sort(file.begin(), file.end());
    sort(words.begin(), words.end());
    for (auto& c : count_) cout << (endsMode ? "excess " : "change ") << c.first << ": " << c.second << "\n";
    cout << "nodes: " << nodes << ", words: " << words.size() << (words == file ? ", the same as in the file" : ", DIFFERENT FROM THE FILE") << endl;
    return words != file;
}
