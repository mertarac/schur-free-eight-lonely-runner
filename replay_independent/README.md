# Anchor-based search (17 primes)

`reanchor.cpp` shows that, for each prime `p` in the table of the paper, a primitive
Schur-free counterexample of Euclidean norm at most `B = 1,797,374` must contain a
multiple of `p`. [`AUDIT.md`](AUDIT.md) explains why the search is exhaustive.

    c++ -O3 -std=c++17 reanchor.cpp -o replay
    ./replay 127 1797374 0        # prime, B, time limit (0 = none)

A run counts only if it prints `CLEAR`, both completion fractions are full and
`leaf = leaf_orbits = actual = 0`. A `TIMEOUT` proves nothing.

- `analytic/`: archived result lines, one per prime.
- `check_analytic.py`: checks those lines and the final counting argument.
- `sweeptest.cpp`: compares the interval acceleration with a direct grid scan.
