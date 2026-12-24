# Ratio-normalized search (19 primes)

A second, separately written solver that gives the final contradiction at the same
cutoff `B = 1,797,374` from a different set of primes. The main proof does not need it.

For each of the 19 primes from 263 to 373 the search finds no residue list, so each
prime divides one of the eight speeds. Their product then divides the product of the
speeds, which is at most `B^8 / 8^4` by AM-GM, while `8^4` times the product of the
primes exceeds `B^8`.

    python3 verify_published.py          # records, fingerprints and arithmetic
    python3 ../verify_all.py --full      # also reruns the searches

## Files

- `modcover_free_height.cpp`: the solver, used for the primes 263 to 283.
- `modcover_shortcore.cpp`: the same search with an exact interval shortcut, used for
  293 to 373. The shortcut is explained in [`INTERVAL_COMPRESSION.md`](INTERVAL_COMPRESSION.md).
- `norm1797374_twosource.json`: result lines, SHA-256 of both sources, final comparison.
- `logs/`: the original output.

The sources are kept byte for byte as fingerprinted. They include `<bits/stdc++.h>` and
`<omp.h>`; where these are missing (clang on macOS), add `-I ../compat`.

    c++ -O3 -std=c++17 -DNW=8 -I ../compat modcover_shortcore.cpp -o solver
    ./solver 293 0 8 -1 1797374   # prime, no time limit, 8 slots, unrestricted, B

## How the search works

Suppose `p` divides no speed. Work with residues up to sign.

1. **Base covers modulo `p`.** Every time `k/p` needs a speed with
   `8 |k v|_p < p`. Scaling by a unit, the pair of classes with the smallest ratio
   `min(|u/v|, |v/u|)` becomes `(1, r)`, and all other pairs then have ratio at least
   `r`. For each `r` the search branches on the classes that can cover an uncovered
   time, or on the classes covering an above-average share of the remaining times.
   Earlier siblings are excluded from later branches. Covers with fewer than eight
   classes are completed in every possible way, repetitions included.
2. **Dyadic lifts.** Going from modulus `d` to `2d`, each residue `a` becomes `a` or
   `a + d`. Only odd times are new. At an odd time the two lifts differ by half a turn,
   so at most one of them is bad; each time gives one clause on the eight high bits.
3. **Parity conditions.** With `O`, `E2`, `E4` the numbers of speeds of 2-adic valuation
   0, 1, 2, a primitive counterexample has `O >= 2`, a multiple of 8,
   `O + 2 E2 >= 4` and `O + E2 + 2 E4 >= 4`. For `d = 4` or `8`, take a good time for
   the speeds divisible by `d` (at most seven, so the known Lonely Runner cases apply)
   and consider its `d` lifts: a speed `v` with `g = gcd(d, v)` spoils at most
   `g * ceil(d / (4g))` of them, and all of them must be spoiled.
4. **Grouping.** From modulus `16p` on, one position may be kept as an explicit set of
   allowed residues while the other seven are lifted. At each odd time missed by the
   seven, the set is intersected with the residues that cover it.
5. **Terminal modulus.** `M` is the least `2^k p` above `2B`; in every run `M^2 > 3 B^2`.
   A signed sum of two or three distinct speeds is nonzero and at most `sqrt(3) B < M` in
   absolute value, so it cannot vanish modulo `M`. No list survives this test, and the
   integer reconstruction code in the source is never reached.
