"""Check the dyadic levels independently of the search, using integer arithmetic."""
from pathlib import Path
import re

root = Path(__file__).resolve().parent
lean = (root / "lean/LonelyRunner8.lean").read_text()
B = int(re.search(r"def B : ℕ := (\d+)", lean)[1])
section = lean.split("def table", 1)[1].split("/-- Input 1", 1)[0]
pairs = [(int(p), int(m)) for p, m in re.findall(r"\((\d+), (\d+)\)", section)]
if len(pairs) != 17 or len(set(p for p, _ in pairs)) != 17:
    raise ValueError("Expected exactly 17 distinct primes")
extra = []
for p, M in pairs:
    record = (root / f"replay_independent/analytic/p{p}.log").read_text()
    if not record.startswith(f"{p} CLEAR B={B} modulus={M} "):
        raise ValueError(f"Archive mismatch for {p}")
    m = p
    levels = []
    while m <= 2*B:
        m *= 2
        if m*m > 3*B*B:
            levels.append(m)
    required = [M]
    if (M//2)**2 > 3*B*B:
        required.insert(0, M//2)
        extra.append(p)
    if m != M or M//4 >= B or levels != required:
        raise ValueError((p, levels, required))
    print(p, *levels)
if extra != [191, 193, 197, 211]:
    raise ValueError(extra)
print("17 chains checked. Extra level:", *extra)
