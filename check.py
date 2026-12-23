"""Checks of this repository that do not need Lean. Needs Python 3.8+ and g++; no packages.

  python check.py              names, programs            (a few minutes)
  python check.py names        every statement in docs/ points to an existing file and Lean theorem
  python check.py programs     compiles and runs the programs on moderate sizes and compares with the papers
  python check.py full         the same with the sizes of the papers        (hours)
  python check.py generators   the data in the Lean files is what the generators in lean/generators produce
  python check.py earlier      the programs in earlier-proofs               (about an hour)

Programs are compiled into the folder build/, which git ignores.
"""
import re
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
LEAN = ROOT / "lean"
failures = []


def report(ok, text):
    print(("ok      " if ok else "FAILED  ") + text, flush=True)
    if not ok:
        failures.append(text)


def compile_cpp(source):
    exe = BUILD / (source.stem + ".exe")
    if not exe.exists() or exe.stat().st_mtime < max(f.stat().st_mtime for f in source.parent.glob("*.*")):
        subprocess.run(["g++", "-O2", "-std=c++17", "-static", "-o", str(exe), str(source)], check=True)
    return exe


def run(source, *args, env=None, cwd=BUILD):
    """Runs a program of the repository and returns its output."""
    import os
    source = ROOT / source
    if source.suffix == ".py":
        command = [sys.executable, str(source)]
    else:
        command = [str(compile_cpp(source))]
    result = subprocess.run(command + [str(a) for a in args], cwd=cwd, env={**os.environ, **(env or {})},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.stdout.decode("utf-8", "replace").replace("\r\n", "\n")


def expect(source, args, *texts, env=None):
    """Runs a program and checks that its output contains all the given texts."""
    start = time.time()
    out = run(source, *args, env=env)
    missing = [t for t in texts if t not in out]
    settings = "".join(f"{k}={v} " for k, v in (env or {}).items())
    report(not missing, f"{settings}{source} {' '.join(map(str, args))}  ({time.time() - start:.0f} s)")
    if missing:
        print("        not found:", missing, "\n        output ends with:", out[-300:])


# ---------------------------------------------------------------- names

def declarations(path):
    """Full names of the theorems, lemmas and definitions in a Lean file."""
    names, spaces = set(), []
    for line in path.read_text(encoding="utf-8").splitlines():
        if m := re.match(r"namespace (\S+)", line):
            spaces.append(m[1])
        elif m := re.match(r"end (\S+)", line):
            if spaces and spaces[-1] == m[1]:
                spaces.pop()
        elif m := re.match(r"(?:@\[[^\]]*\] )?(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev|inductive) (\S+)", line):
            names.add(".".join(spaces + [m[1]]))
    return names


def check_names():
    pages = [ROOT / "README.md", LEAN / "README.md", ROOT / "earlier-proofs" / "README.md", *sorted((ROOT / "docs").glob("*.md"))]
    text, listed, dead, wrong = "", set(), [], []
    for page in pages:
        s = page.read_text(encoding="utf-8")
        text += s
        for label, target in re.findall(r"\[([^\]]*)\]\(([^)\s]+)\)", s):
            if target.startswith(("http", "#")):
                continue
            path = page.parent / target.split("#")[0]
            if not path.exists():
                dead.append(f"{page.name}: {target}")
            elif path.suffix == ".lean" and (m := re.fullmatch(r"`([\w.']+)`", label)) and not m[1].endswith(".lean"):
                listed.add("IsoStrip." + m[1])
                if "IsoStrip." + m[1] not in declarations(path):
                    wrong.append(f"{page.name}: {m[1]} is not in {target}")
    report(not dead, "every link in the documentation leads to an existing file" + "".join("\n        " + d for d in dead))
    report(not wrong, f"the {len(listed)} Lean names in the documentation exist" + "".join("\n        " + w for w in wrong))

    printed = set(re.findall(r"#print axioms (\S+)", (LEAN / "Axioms.lean").read_text(encoding="utf-8")))
    difference = sorted(listed ^ printed)
    report(not difference, "lean/Axioms.lean checks exactly these names" + "".join("\n        " + d for d in difference))

    main = {n for n in declarations(LEAN / "IsoStrip" / "MainResults.lean") if re.search(rf"theorem {n.split('.')[-1]}\b", (LEAN / "IsoStrip" / "MainResults.lean").read_text(encoding="utf-8"))}
    report(main <= listed, "every theorem of MainResults.lean is in the documentation" + "".join("\n        " + d for d in sorted(main - listed)))

    code = [p for folder in ("programs", "earlier-proofs", "lean/generators") for p in (ROOT / folder).rglob("*") if p.suffix in (".cpp", ".py", ".h")]
    unknown = [p.name for p in code if p.name not in text]
    report(not unknown, f"the documentation mentions all {len(code)} program files" + "".join("\n        " + u for u in unknown))

    modules = {".".join(p.relative_to(LEAN).with_suffix("").parts) for p in (LEAN / "IsoStrip").rglob("*.lean")}
    imports = {i for p in [LEAN / "IsoStrip.lean", *(LEAN / "IsoStrip").rglob("*.lean")] for i in re.findall(r"^import (IsoStrip\S*)", p.read_text(encoding="utf-8"), re.M)}
    report(modules == imports, f"all {len(modules)} Lean files are part of the project" + "".join("\n        " + d for d in sorted(modules ^ imports)))
    incomplete = [p.name for p in LEAN.rglob("*.lean") if ".lake" not in p.parts and re.search(r"\b(sorry|native_decide|axiom)\b", re.sub(r"/-.*?-/|--.*|`[^`]*`", "", p.read_text(encoding="utf-8"), flags=re.S))]
    report(not incomplete, "no sorry, native_decide or axiom in the Lean files" + "".join("\n        " + i for i in incomplete))


# ---------------------------------------------------------------- programs

FIVE = [4, 3, 3, 3, 3, 3, 3, 4, 3, 4, 3, 3, 2, 3, 2, 2, 3, 2, 3, 2, 3]
SIX = [5, 4, 5, 4, 4, 4, 4, 4, 3, 4, 5, 5, 4, 4, 3, 4, 5, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3, 3, 3, 3, 3, 4]


def excess(n, k):
    """T(n,k) - n as stated in Paper A, Theorems 1, 2, 4, 17 and 22."""
    if k == 3 and n >= 5:
        return 2 - n % 2
    if k == 4:
        return 3 if n == 1 else 1 if n == 11 else 2 if n <= 13 else 2 - n % 2
    if k == 5:
        return FIVE[n - 1] if n <= 21 else 2
    if k == 6:
        return SIX[n - 1] if n <= 34 else 3
    return 0 if k == 2 and n >= 4 else None


def exact_values(k, largest):
    start = time.time()
    out = run("programs/exact_values.cpp", k, largest)
    found = {int(n): int(e) for n, e in re.findall(r" n=(\d+) T=\d+ excess=(-?\d+)", out)}
    bad = [n for n in range(1, largest + 1) if n not in found or excess(n, k) not in (None, found[n])]
    report(not bad, f"T(n,{k}) for n <= {largest} agrees with Paper A  ({time.time() - start:.0f} s)" + (f"  wrong: {bad}" if bad else ""))


def extremal_sets(largest):
    out = run("programs/exact_values.cpp", 4, largest, 22, "four-rows")
    found = {int(n): int(c) for n, c in re.findall(r" n=(\d+) .* optimal=(\d+)", out)}
    good = found == {n: 2 * n + 16 for n in range(22, largest + 1, 2)}
    report(good, f"four rows: 2n + 16 extremal sets for even 22 <= n <= {largest}")


def check_programs(full):
    for k, moderate, paper in ((2, 40, 40), (3, 61, 61), (4, 63, 63), (5, 60, 204), (6, 36, 75)):
        exact_values(k, paper if full else moderate)
    extremal_sets(256 if full else 128)
    out = run("programs/exact_values.cpp", 5, 60 if full else 30, 26)
    found = {int(n): int(c) for n, c in re.findall(r" n=(\d+) .* optimal=(\d+)", out)}
    count = lambda n: 44 * n - 104 if n % 2 == 0 else 4 * n + 48 if n % 4 == 3 else 4 * n + 50
    report(found == {n: count(n) for n in range(26, (60 if full else 30) + 1)}, f"five rows: number of extremal sets for 26 <= n <= {max(found)}")
    if full:
        out = run("programs/exact_values_check.py", 4, 63)
        found = {int(n): int(e) for n, e in re.findall(r"T\((\d+),4\) = \d+\s+excess (\d+)", out)}
        report(all(found.get(n) == excess(n, 4) for n in range(1, 64)), "programs/exact_values_check.py 4 63")
    expect("programs/explicit_sets.cpp", [], "n=12 k=6 points=17 excess=5 triangles=0", "n=17 k=6 points=22 excess=5 triangles=0",
           "381 of 381", "all sets are isosceles-free")

    six = "programs/six-rows/"
    nodes = ("nodes: 43712573", "nodes: 20659769", "nodes: 12159206")
    expect(six + "ends_and_transitions.cpp", [], "excess 1: 11414", "excess 2: 372", "excess 3: 6", "ends: 11792, nodes: 349568", *nodes)
    expect(six + "check_ends_and_transitions.cpp", ["ends"], "nodes: 349568, words: 11792, the same as in the file")
    if full:
        expect(six + "check_ends_and_transitions.cpp", ["transitions"], "nodes: 76531548, words: 3647, the same as in the file")
    two, three = "n=18: 6  n=20: 15  n=24: 16  n=26: 25  n=34: 1\n", "n=20: 2  n=24: 2  n=26: 2\n"
    expect(six + "join_all_lengths.cpp", [35], "sets with n+4 points, n >= 35: none", "at most 3 long runs, sets with n+4 points, n >= 35: none")
    expect(six + "join_given_lengths.cpp", [120 if full else 60], two, three)
    if full:
        expect(six + "join_all_lengths.cpp", [1], two, three)

    for k, length in zip(range(2, 12), (2, 3, 6, 10, 11, 23, 40, 57, 70, 70)):
        if k <= 10 or full:
            expect("programs/long_blocks.cpp", [k], f"k={k} L={length} ")
            expect("programs/long_blocks_check.cpp", [k], f"k={k} L={length} ")
    for k, width, best in ((6, 8, 3), (7, 8, 4), (8, 6, 4)):
        expect("programs/end_blocks.cpp", [k, width], f"best excess {best}")
    for k, moderate, paper, best in ((3, 20, 29, 10), (4, 16, 18, 18)):
        out = run("programs/alpha_only.cpp", k, paper if full else moderate)
        found = [int(e) for e in re.findall(r"excess=(\d+)", out)]
        report(len(found) == (paper if full else moderate) and max(found) == found[13] == best, f"type (alpha) only, {k} rows: largest excess {best}, at n = 14")


# ---------------------------------------------------------------- generators

def check_generators():
    folder = BUILD / "generated"
    for sub in ("Four", "Five"):
        (folder / "IsoStrip" / sub).mkdir(parents=True, exist_ok=True)
    gen = "lean/generators/"
    squeeze = lambda s: re.sub(r"\s+", "", s)
    lean = lambda name: (LEAN / "IsoStrip" / name).read_text(encoding="utf-8")

    def contained(text, name):
        report(all(squeeze(line) in squeeze(lean(name)) for line in text), f"data of {name}")

    run(gen + "gen_five.py", cwd=folder)
    run(gen + "gen_five_base.cpp", 8000, 4, "write", cwd=folder)
    run(gen + "gen_five_first.cpp", 8000, 4, "write", cwd=folder)
    run(gen + "gen_four_odd.cpp", 36, 9, "IsoStrip/Four/OddData.lean", 1, cwd=folder)
    run(gen + "gen_four_odd.cpp", 36, 9, "IsoStrip/Four/EvenData.lean", 0, cwd=folder)
    run(gen + "gen_odd.cpp", cwd=folder)
    four = run(gen + "gen_four.cpp", 256, "tight.txt", cwd=folder)
    contained([l for l in four.splitlines() if l.startswith("def ")], "Four/Data.lean")
    files = sorted((folder / "IsoStrip").rglob("*.lean"))
    different = [f.name for f in files if f.read_text(encoding="utf-8") != lean(f.relative_to(folder / "IsoStrip"))]
    report(len(files) == 26 and not different, f"{len(files)} generated files are the same as in lean/IsoStrip" + "".join("\n        " + d for d in different))
    contained([(folder / "tight.txt").read_text(encoding="utf-8")], "Four/TightData.lean")
    contained([(folder / "odd_data.lean").read_text(encoding="utf-8")], "Three/Odd.lean")
    numbers = lambda s: [l for l in s.splitlines() if re.fullmatch(r"\d{100,}|0x[0-9a-f]+", l.strip())]
    for program, name, count in (("gen_three.cpp", "Three/Upper.lean", 2), ("gen_two.cpp", "Two/Main.lean", 2), ("gen_defs_tab.py", "Five/Defs.lean", 1)):
        found = numbers(run(gen + program, cwd=folder))
        report(len(found) == count, f"{program} prints {count} numbers")
        contained(found, name)


# ---------------------------------------------------------------- earlier proofs

def check_earlier():
    three, four, five = "earlier-proofs/three-rows/", "earlier-proofs/four-rows/", "earlier-proofs/five-rows/"
    expect(three + "small_values.py", [])
    expect(three + "automaton.py", [3], "sup excess = 2")
    expect(three + "equality.cpp", [])
    expect(three + "prefix.cpp", [150], "mismatches=0 tail-period-violations=0 impure-prefixes=0")
    expect(three + "prefix_check.py", [26])
    expect(four + "auto4.cpp", [4, 10, 3], "for n>=2: 2", env={"CERT": "cert4.bin"})
    expect(four + "check_cert4.cpp", ["cert4.bin"], "CERTIFICATE ACCEPTED")
    expect(four + "auto4two.cpp", [10, 6], "extends 6 more steps: 0", env={"CERT": "cert_pre.bin"})
    expect(four + "check_two.cpp", ["pre", 10, "cert_pre.bin"], "CERTIFICATE ACCEPTED")
    expect(four + "auto4fin.cpp", [10, 6], "surviving all checks: 0", env={"CERT": "cert_fin.bin"})
    expect(four + "check_two.cpp", ["fin", 10, "cert_fin.bin"], "CERTIFICATE ACCEPTED")
    expect(four + "prefix4.cpp", [41])
    expect(four + "ladder5.cpp", [30], "complete ladders: 0")
    for r in (0, 1):
        for length in (6, 7, 8, 9, 10, 11, 12, -1, -2):
            expect(four + "ladfold.cpp", [0, r, length, 12, 12], "can still fail=0")
    expect(four + "oddlad5.cpp", [60], "counterexamples: 0")
    expect(four + "twoRun.cpp", [14, 60], "valid two-run sets=136")
    expect(four + "attach.cpp", [100], "complete sets found=0, nodes=243660, deepest Y=12")
    expect(four + "attsig.cpp", [100, 1000], "new signatures: 0")
    expect(four + "leftend.cpp", [61], "left ends 248, types 32")
    expect(four + "singw.cpp", [64, 2], "longest word with non-staircase middle: 12")
    expect(five + "sym5.cpp", [], "nodes=9768364 found=0", env={"TGT": "3", "NMIN": "205"})
    expect(five + "indep5.cpp", [], "nodes=12668646 found=0")


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode not in ("all", "names", "programs", "full", "generators", "earlier"):
        sys.exit(__doc__)
    BUILD.mkdir(exist_ok=True)
    if mode in ("all", "names"):
        check_names()
    if mode in ("all", "programs", "full"):
        check_programs(mode == "full")
    if mode == "generators":
        check_generators()
    if mode == "earlier":
        check_earlier()
    print("\nall checks passed" if not failures else f"\n{len(failures)} checks failed")
    sys.exit(bool(failures))
