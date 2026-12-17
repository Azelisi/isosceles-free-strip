import itertools, sys

MAXL = int(sys.argv[1])
TW = 8


def isosceles(p, q, r):
    if (q[0] - p[0]) * (r[1] - p[1]) == (q[1] - p[1]) * (r[0] - p[0]):
        return False
    d = sorted([(p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2,
                (q[0] - r[0]) ** 2 + (q[1] - r[1]) ** 2,
                (p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2])
    return d[0] == d[1] or d[1] == d[2]


def free(cols):
    pts = [(x + 1, y) for x, c in enumerate(cols) for y in range(3) if c >> y & 1]
    last = len(cols)
    for t in itertools.combinations(pts, 3):
        if any(p[0] == last for p in t) and isosceles(*t):
            return False
    return True


def kind(c):
    return {0: "E", 1: "Sa", 2: "Sb", 4: "Sc", 3: "Dab", 6: "Dbc"}.get(c, "bad")


def far(c):
    return 4 if c == 3 else 1


def tmax(k):
    if k in (1, 2):
        return 2
    if k in (3, 4):
        return 1
    return 1 if k % 2 else 2


def admissible(cols):
    k = len(cols)
    for c in cols:
        if kind(c) == "bad":
            return False
    if cols[0] != 3 or (k >= 2 and cols[1] != far(cols[0])):
        return False
    E = 0
    for i, c in enumerate(cols, 1):
        E += bin(c).count("1") - 1
        if E < 0 or E > tmax(i) or (i % 2 == 0 and E < 1):
            return False
    D = [i for i, c in enumerate(cols) if c in (3, 6)]
    for a in D:
        for b in D:
            if 0 < b - a <= 2:
                return False
    for i in range(1, k - 1):
        c = cols[i]
        if c in (3, 6):
            l, r = cols[i - 1], cols[i + 1]
            if not ((l == 0 and r == far(c)) or (r == 0 and l == far(c))):
                return False
        if c == 0:
            nd = (cols[i - 1] in (3, 6)) + (cols[i + 1] in (3, 6))
            if nd != 1:
                return False
    return True


level = [[3]]
tails = {}
for L in range(2, MAXL + 1):
    nxt = []
    for p in level:
        for c in range(8):
            q = p + [c]
            if admissible(q) and free(q):
                nxt.append(q)
    level = nxt
    if L > TW + 1:
        assert all(all(c == 4 for c in q[1:L - TW]) for q in level), "impure far region"
        tails[L] = {"".join(map(str, q[-TW:])) for q in level}
    print(L, len(level), flush=True)
for L in tails:
    if L + 2 in tails:
        print(L, L + 2, tails[L] == tails[L + 2])
print(sorted(tails[MAXL]))
print(sorted(tails[MAXL - 1]))
