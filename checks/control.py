"""Positive control: can the solver find near-tight sets when they are allowed?

A search that always answers "CLEAR" would be worthless. This script patches
replay_independent/reanchor.cpp so that Schur triples are permitted and
survivors are printed instead of stopping the run, then compares the survivors
of height <= N with an independent brute force (small_bruteforce.cpp).

Usage: control.py BRUTE_EXE CXX [CXXFLAGS...]
"""
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
N, B, PRIMES = 64, 1500, (41, 53)

PATCHES = [
    # no congruence filter at large moduli
    ("const bool late=int64_t(n)*n>3LL*lim*lim;", "const bool late=false;"),
    # keep signed triples at the terminal modulus
    ("if((x[i]+u*x[j]+v*x[k])%n==0)return;", "{}"),
    # keep genuine Schur triples among reconstructed integer sets
    ("for(int i=0;i<8;i++)for(int j=0;j<i;j++)if(binary_search(x.begin(),x.end(),x[i]+x[j]))return false;", ""),
    # report every survivor instead of stopping at the first
    ('found=quit=true;for(int a:actual)cerr<<a<<" ";cerr<<endl;return;',
     'cout<<"SURV";for(int a:actual)cout<<" "<<a;cout<<"\\n";'),
]


def main():
    brute, cxx = sys.argv[1], sys.argv[2:]
    src = (ROOT / "replay_independent" / "reanchor.cpp").read_text()
    for old, new in PATCHES:
        assert src.count(old) == 1, old
        src = src.replace(old, new)
    listing = subprocess.run([brute, str(N)], check=True, text=True, capture_output=True).stdout
    truth = {tuple(map(int, s.split())) for s in listing.splitlines()}
    assert truth and all(any(a + b in v for a in v for b in v if a < b) for v in truth), \
        "brute force found a Schur-free set below 1/8"
    with tempfile.TemporaryDirectory() as d:
        cpp, exe = Path(d) / "control.cpp", Path(d) / "control"
        cpp.write_text(src)
        subprocess.run([*cxx, str(cpp), "-o", str(exe)], check=True)
        runs = {p: subprocess.Popen([str(exe), str(p), str(B), "0"], text=True,
                                    stdout=subprocess.PIPE) for p in PRIMES}
        for p, run in runs.items():
            out = run.communicate()[0]
            assert run.returncode == 0 and f"{p} CLEAR" in out
            found = {tuple(map(int, s.split()[1:])) for s in out.splitlines() if s.startswith("SURV")}
            found = {v for v in found if max(v) <= N}
            want = {v for v in truth if all(x % p for x in v)}
            assert found == want, (p, len(found), len(want))
            print(f"p={p}: solver and brute force agree on {len(want)} sets of height <= {N}")


if __name__ == "__main__":
    main()
