"""Resumable parallel driver for symk: python symk_run.py EXE STATE_DIR WORKERS BUDGET  (K, TGT, NMIN, NPAR from the environment).
STATE_DIR/state.json holds the open jobs and the totals; a batch counts only when finished, so a killed run can be restarted."""
import json, os, re, subprocess, sys, time
exe, sd, W, B = os.path.abspath(sys.argv[1]), sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
os.makedirs(sd, exist_ok=True)
sf = os.path.join(sd, "state.json")
par = {k: os.environ.get(k) for k in ("K", "TGT", "NMIN", "NPAR")}
st = json.load(open(sf)) if os.path.exists(sf) else dict(par=par, open=["| 0"], nodes=0, found=0, unk=0, maxDepth=0, secs=0.0, words=[])
assert st["par"] == par, "parameters differ from the saved state"
run, n, last = {}, 0, 0
flags = 0x4000 if os.name == "nt" else 0
def save():
    d = dict(st); d["open"] = st["open"] + [j for r in run.values() for j in r[1]]
    json.dump(d, open(sf + ".tmp", "w")); os.replace(sf + ".tmp", sf)
def log(s):
    open(os.path.join(sd, "log.txt"), "a").write(time.strftime("%m-%d %H:%M:%S ") + s + "\n")
while st["open"] or run:
    while st["open"] and len(run) < W:
        st["open"].sort(key=lambda j: -len(j.split()))
        k = max(1, len(st["open"]) // (3 * W))
        batch, st["open"] = st["open"][:k], st["open"][k:]
        n += 1; f = os.path.join(sd, f"w{n % 1000}")
        open(f + ".in", "w", newline="\n").write("\n".join(batch) + "\n")
        env = dict(os.environ, JOBS=f + ".in", REST=f + ".rest", BUDGET=str(B), PRINTALL="1")
        p = subprocess.Popen([exe], env=env, stdout=open(f + ".out", "w"), stderr=subprocess.DEVNULL, creationflags=flags)
        run[n] = (p, batch, f, time.time())
    for i, (p, batch, f, t0) in list(run.items()):
        if p.poll() is None: continue
        out = open(f + ".out").read()
        m = re.search(r"nodes=(\d+) found=(\d+) maxDepth=(\d+).*unknownFM=(\d+)", out)
        if p.returncode or not m or "limit" in out:
            log(f"FAILED rc={p.returncode} {f}"); save(); sys.exit(1)
        st["nodes"] += int(m[1]); st["found"] += int(m[2]); st["maxDepth"] = max(st["maxDepth"], int(m[3])); st["unk"] += int(m[4])
        st["secs"] += time.time() - t0
        st["words"] += [l for l in out.splitlines() if l.startswith("FOUND")]
        st["open"] += [l for l in open(f + ".rest").read().splitlines() if l.strip()]
        del run[i]
        for e in (".in", ".rest", ".out"): os.remove(f + e)
        if time.time() - last > 10 or not (st["open"] or run):
            save(); last = time.time()
            log(f"nodes={st['nodes']} found={st['found']} unk={st['unk']} open={len(st['open'])} minlen={min([len(j.split())-2 for j in st['open']], default=0)} maxDepth={st['maxDepth']} cpu_h={st['secs']/3600:.2f}")
    time.sleep(0.02)
save(); log("DONE"); print(f"DONE nodes={st['nodes']} found={st['found']} unknownFM={st['unk']} maxDepth={st['maxDepth']}")
