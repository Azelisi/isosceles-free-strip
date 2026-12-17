import sys
import time
from collections import Counter

ROWS = int(sys.argv[1]) if len(sys.argv) > 1 else 4
NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 63
COLS = [c for c in range(1 << ROWS)]


def d2(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


class Board:
    def __init__(self):
        self.pts = []
        self.ptset = set()
        self.cnt = {}

    def creates_isosceles(self, p):
        groups = {}
        for a in self.pts:
            groups.setdefault(d2(a, p), []).append(a)
        for g in groups.values():
            if len(g) >= 3:
                return True
            if len(g) == 2:
                a, b = g
                if a[0] + b[0] != 2 * p[0] or a[1] + b[1] != 2 * p[1]:
                    return True
        for a in self.pts:
            d = d2(a, p)
            k = self.cnt[a][d]
            if k:
                mirror = (2 * a[0] - p[0], 2 * a[1] - p[1])
                if k - (1 if mirror in self.ptset else 0) > 0:
                    return True
        return False

    def add(self, p):
        c = Counter()
        for a in self.pts:
            d = d2(a, p)
            self.cnt[a][d] += 1
            c[d] += 1
        self.cnt[p] = c
        self.pts.append(p)
        self.ptset.add(p)

    def remove(self):
        p = self.pts.pop()
        self.ptset.discard(p)
        del self.cnt[p]
        for a in self.pts:
            self.cnt[a][d2(a, p)] -= 1


def exists(n, ex, t):
    b = Board()
    nodes = 0

    def rec(k, E):
        nonlocal nodes
        nodes += 1
        if k == n:
            return E == ex
        x = k + 1
        for c in COLS:
            e = E + bin(c).count("1") - 1
            if x < n and e > t[x]:
                continue
            if e < ex - t[n - x]:
                continue
            if x == n and e != ex:
                continue
            added = 0
            ok = True
            for y in range(ROWS):
                if c >> y & 1:
                    p = (x, y)
                    if b.creates_isosceles(p):
                        ok = False
                        break
                    b.add(p)
                    added += 1
            if ok and rec(x, e):
                for _ in range(added):
                    b.remove()
                return True
            for _ in range(added):
                b.remove()
        return False

    found = rec(0, 0)
    return found, nodes


t = {0: 0}
for n in range(1, NMAX + 1):
    t0 = time.time()
    total = 0
    for ex in range(t[n - 1] + ROWS - 1, -2, -1):
        found, nodes = exists(n, ex, t)
        total += nodes
        if found:
            t[n] = ex
            break
    print(f"T({n},{ROWS}) = {n + t[n]}  excess {t[n]}  nodes {total}  {time.time() - t0:.1f}s", flush=True)

