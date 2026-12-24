"""Check the 19-prime certificate at B = 1,797,374 (standard library only).

Checks source fingerprints, every recorded result line, completeness of the
branch counts, zero terminal survivors, the modulus condition M^2 > 3B^2 and the
final integer inequality. It does not rerun the searches: ../verify_all.py does.
"""
import hashlib
import json
import math
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPECTED = [263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331,
            337, 347, 349, 353, 359, 367, 373]


def is_prime(p):
    return p >= 2 and all(p % k for k in range(2, math.isqrt(p) + 1))


def decode(line, B):
    """Validate one solver result line; return (p, terminal modulus, height)."""
    m = re.match(r"^(\d+) weight<=56 UNSAT nodes=(\d+) branches=(\d+)/(\d+) ", line)
    assert m, line
    p = int(m[1])
    assert is_prime(p) and p > 8

    def field(k):
        v = re.search(r"(?:^| )" + k + r"=(\d+)(?= |$)", line)
        assert v, k
        return int(v[1])

    M, Q, h = field("final_mod"), field("liftq"), field("heightB")
    assert field("unrestricted") == 1
    assert field("finalsurvive") == field("actual_evaluated") == field("shortvectors") == 0
    assert M == p * Q and Q >= 2 and Q & (Q - 1) == 0
    assert M > 2 * h and M // 2 <= 2 * h and M * M > 3 * B * B
    # Number of normalized pairs (1, r) with r = min(|r|, |1/r|) mod p.
    n = (p - 1) // 2
    branches = sum(1 for r in range(2, n + 1) if r <= min(pow(r, -1, p), p - pow(r, -1, p)))
    assert branches == int(m[3]) == int(m[4]) and branches > 0
    return p, M, h


def check():
    z = json.loads((HERE / "norm1797374_twosource.json").read_text())
    B = z["B"]
    assert B == 1797374
    for name, digest in z["solver_sha256"].items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, name
    primes, moduli = [], []
    for r in z["records"]:
        p, M, h = decode(r["line"], B)
        assert p == r["p"] and p not in primes and h == B
        assert r["solver"] in z["solver_sha256"]
        assert (" shortcore=" in r["line"]) == (r["solver"] == "modcover_shortcore.cpp")
        assert r["line"] in (HERE / r["log"]).read_text().splitlines()
        primes.append(p)
        moduli.append(M)
    assert sorted(primes) == EXPECTED
    left, right = math.prod(primes) * 8**4, B**8
    assert [left, right] == z["integer_comparison"] and left > right
    print(f"PASS B={B}: {len(primes)} mandatory primes, min M={min(moduli)}, "
          f"4096*product={left} > {right}=B^8")


if __name__ == "__main__":
    check()
