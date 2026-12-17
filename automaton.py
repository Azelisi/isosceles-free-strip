import itertools, sys

R = 3
W = int(sys.argv[1]) if len(sys.argv) > 1 else 3


def iso(p, q, r):
    (ax, ay), (bx, by), (cx, cy) = p, q, r
    if (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) == 0:
        return False
    d1 = (ax - bx) ** 2 + (ay - by) ** 2
    d2 = (bx - cx) ** 2 + (by - cy) ** 2
    d3 = (ax - cx) ** 2 + (ay - cy) ** 2
    return d1 == d2 or d2 == d3 or d1 == d3


def pts(cols, x0=0):
    return [(x0 + i, y) for i, c in enumerate(cols) for y in range(R) if c >> y & 1]


def ok_window(cols):
    last = len(cols) - 1
    P = pts(cols)
    newp = [p for p in P if p[0] == last]
    for t in itertools.combinations(P, 3):
        if any(p in newp for p in t) and iso(*t):
            return False
    return True


states = list(itertools.product(range(8), repeat=W))
trans = {}
for s in states:
    trans[s] = []
    for c in range(8):
        if ok_window(list(s) + [c]):
            trans[s].append((s[1:] + (c,), c))

wt = lambda c: bin(c).count("1") - 1
NEG = -10**9
start = (0,) * W

F = {s: NEG for s in states}
F[start] = 0
for it in range(10000):
    changed = False
    for s in states:
        if F[s] == NEG:
            continue
        for t, c in trans[s]:
            v = F[s] + wt(c)
            if v > F[t]:
                F[t] = v
                changed = True
    if not changed:
        break
    if max(F.values()) > 50:
        print("diverges: positive cycle")
        sys.exit()
print("W =", W, "converged after", it, "iterations; sup excess =", max(F.values()))

G = {s: 0 for s in states}
for it in range(10000):
    changed = False
    for s in states:
        for t, c in trans[s]:
            v = wt(c) + G[t]
            if v > G[s]:
                G[s] = v
                changed = True
    if not changed:
        break

sup = max(F.values())
tight = {s for s in states if F[s] != NEG and F[s] + G[s] == sup}
print("tight states:", len(tight))
edges = [(s, t, c) for s in tight for t, c in trans[s] if t in tight and F[s] + wt(c) == F[t] and G[s] == wt(c) + G[t]]


def show(s):
    return "|".join("".join("X" if c >> y & 1 else "." for c in s) for y in range(R - 1, -1, -1))


adj = {}
for s, t, c in edges:
    adj.setdefault(s, []).append(t)
idx, low, onst, st, comps, counter = {}, {}, set(), [], [], [0]
sys.setrecursionlimit(100000)


def tarjan(v):
    idx[v] = low[v] = counter[0]; counter[0] += 1
    st.append(v); onst.add(v)
    for w in adj.get(v, []):
        if w not in idx:
            tarjan(w); low[v] = min(low[v], low[w])
        elif w in onst:
            low[v] = min(low[v], idx[w])
    if low[v] == idx[v]:
        comp = []
        while True:
            w = st.pop(); onst.discard(w); comp.append(w)
            if w == v:
                break
        comps.append(comp)


for v in tight:
    if v not in idx:
        tarjan(v)
for comp in comps:
    cyc = len(comp) > 1 or comp[0] in adj.get(comp[0], [])
    if cyc:
        print("tight cycle component, F =", F[comp[0]], ":", [show(s) for s in comp])
