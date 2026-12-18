from itertools import combinations

GRIDS = {
    "6x12": """X..........X
X..........X
............
X..........X
X........X.X
.XXXXXXX.X..""",
    "6x17": """X...............X
X...............X
.................
X...............X
X...............X
.XXXXXXX.XXXXXXX.""",
}


def d2(a, b):
    return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2


for name, g in GRIDS.items():
    rows = g.split("\n")
    pts = [(x, y) for y, r in enumerate(reversed(rows)) for x, c in enumerate(r) if c == "X"]
    bad = 0
    for a, b, c in combinations(pts, 3):
        if (b[0] - a[0]) * (c[1] - a[1]) == (b[1] - a[1]) * (c[0] - a[0]):
            continue
        u, v, w = d2(a, b), d2(b, c), d2(a, c)
        bad += u == v or v == w or u == w
    k = len(rows[0])
    print(f"{name}: {len(pts)} points, isosceles triangles: {bad}, Wu's bound k+4 = {k + 4}")
