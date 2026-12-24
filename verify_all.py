"""Check the computational part of the proof.

    python3 verify_all.py          exact arithmetic and archived records (seconds)
    python3 verify_all.py --full   also recompile and rerun every search (about a minute)

Needs Python 3.9+ and, for --full, a C++17 compiler (set CXX to choose one).
OpenMP is not required. Exit status 0 means that every check passed.
"""
import json
import os
import re
import shlex
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BUILD = ROOT / "build"
B = 1797374
CXX = shlex.split(os.environ.get("CXX", "c++")) + ["-O3", "-std=c++17", "-w"]


def run(*cmd):
    r = subprocess.run([str(c) for c in cmd], cwd=ROOT, text=True, capture_output=True)
    if r.returncode:
        sys.exit(f"FAILED: {' '.join(map(str, cmd))}\n{r.stdout}{r.stderr}")
    return r.stdout


def untimed(line):
    """A result line without its running time, the only machine-dependent field."""
    return re.sub(r" (time|seconds)=[-+.\de]+", "", line.strip())


def quick():
    out = run(sys.executable, "norm_cutoff/audit_source_cutoff.py")
    assert f"strict norm cutoff {B}" in out
    print(out, end="")
    out = run(sys.executable, "norm_cutoff/lattice_prefix_combined.py")
    assert f"floor(norm bound) {B - 1}" in out
    print("second implementation of the cutoff agrees")
    out = run(sys.executable, "replay_independent/check_analytic.py")
    assert "complete: required distinct primes =17" in out
    print(out, end="")
    print(run(sys.executable, "final_prime_certificate/verify_published.py"), end="")
    # The Lean hypothesis must quote exactly the primes and moduli that were searched.
    lean = (ROOT / "lean" / "LonelyRunner8.lean").read_text()
    table = lean[lean.index("def table"):lean.index("/-- Input 1")]
    stated = {tuple(map(int, m)) for m in re.findall(r"\((\d+), (\d+)\)", table)}
    searched, rows = set(), set()
    for log in (ROOT / "replay_independent" / "analytic").glob("p*.log"):
        m = re.match(r"(\d+) CLEAR B=(\d+) modulus=(\d+) ", log.read_text())
        assert int(m[2]) == B
        searched.add((int(m[1]), int(m[3])))
        counts = re.search(r"families=(\d+/\d+) packets8=(\d+/\d+)", log.read_text())
        rows.add((m[1], m[3], *counts.groups()))
    assert stated == searched and len(stated) == 17
    print("Lean table matches the 17 archived searches")
    # So must the table printed in the paper.
    tex = (ROOT / "paper" / "sections" / "independent_mandatory.tex").read_text()
    printed = {tuple(c.strip().replace(",", "") for c in row)
               for row in re.findall(r"^(\d+) & ([\d,]+) & ([\d,/]+) & ([\d,/]+) \\\\$", tex, re.M)}
    assert printed == rows
    print("table in the paper matches the 17 archived searches")


def build(name, source, *flags):
    exe = BUILD / name
    run(*CXX, *flags, ROOT / source, "-o", exe)
    return exe


def full():
    BUILD.mkdir(exist_ok=True)
    # compat/ supplies <bits/stdc++.h> and a single-threaded <omp.h>, so that the
    # fingerprinted solver sources also compile with clang on macOS.
    compat = ("-DNW=8", "-I", ROOT / "compat")
    sources = {
        "reanchor": ("replay_independent/reanchor.cpp",),
        "sweeptest": ("replay_independent/sweeptest.cpp",),
        "modcover_free_height": ("final_prime_certificate/modcover_free_height.cpp", *compat),
        "modcover_shortcore": ("final_prime_certificate/modcover_shortcore.cpp", *compat),
        "rank2_planes": ("checks/rank2_planes.cpp", "-pthread"),
        "small_bruteforce": ("checks/small_bruteforce.cpp",),
    }
    jobs = []
    for log in (ROOT / "replay_independent" / "analytic").glob("p*.log"):
        p = int(log.stem[1:])
        jobs.append((p, "reanchor", (p, B, 0), log.read_text()))
    manifest = json.loads((ROOT / "final_prime_certificate" / "norm1797374_twosource.json").read_text())
    for r in manifest["records"]:
        jobs.append((r["p"], r["solver"][:-4], (r["p"], 0, 8, -1, B), r["line"]))
    jobs.sort(reverse=True)

    with ThreadPoolExecutor(max(1, (os.cpu_count() or 2) - 1)) as pool:
        built = {n: pool.submit(build, n, *a) for n, a in sources.items()}
        exe = {n: f.result() for n, f in built.items()}

        def replay(job):
            p, solver, args, archived = job
            assert untimed(run(exe[solver], *args)) == untimed(archived), (p, solver)
            return solver

        sweep = pool.submit(run, exe["sweeptest"])
        control = pool.submit(run, sys.executable, "checks/control.py", exe["small_bruteforce"], *CXX)
        done = list(pool.map(replay, jobs))
        assert len(done) == 36 and done.count("reanchor") == 17
        print("replayed 36 searches (17 + 19 primes): identical to the archived results")
        print(sweep.result(), end="")
        print(control.result(), end="")
    # uses every core by itself
    print("rank-two planes:", run(exe["rank2_planes"]), end="")


if __name__ == "__main__":
    start = time.time()
    if set(sys.argv[1:]) - {"--full"}:
        sys.exit(__doc__)
    quick()
    if "--full" in sys.argv:
        full()
    print(f"ALL CHECKS PASSED in {time.time() - start:.0f} s")
