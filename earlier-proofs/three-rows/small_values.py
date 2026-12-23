import itertools


def isosceles(p, q, r):
    if (q[0] - p[0]) * (r[1] - p[1]) == (q[1] - p[1]) * (r[0] - p[0]):
        return False
    d = sorted([(p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2,
                (q[0] - r[0]) ** 2 + (q[1] - r[1]) ** 2,
                (p[0] - r[0]) ** 2 + (p[1] - r[1]) ** 2])
    return d[0] == d[1] or d[1] == d[2]


for k in range(1, 7):
    cells = [(x, y) for x in range(k) for y in range(3)]
    best = 0
    for m in range(1 << len(cells)):
        if bin(m).count("1") <= best:
            continue
        S = [cells[i] for i in range(len(cells)) if m >> i & 1]
        if all(not isosceles(*t) for t in itertools.combinations(S, 3)):
            best = len(S)
    print(f"T({k},3) = {best}")
