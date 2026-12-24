# Independent verification of the bounded prime-exclusion layer

This note addresses **only** the finite Euclidean-height reduction below,
not the separate normal-flag/rank proofs giving an upper bound on the
height of a putative counterexample. The programs here were written
independently of the original C++ prime solver.

## Claim to certify
For each completed prime p, any primitive, distinct, positive Schur-free
integer octuple v with norm at most B = 1797374 and maximum loneliness
strictly below 1/8 must have p dividing one of its speeds. A run marked
TIMEOUT or a partially populated family/packet count proves nothing.

## Exhaustiveness
At every rational time each counterexample must have some strictly bad
coordinate; equality with 1/8 is good. Fix p not dividing any speed, and let
M=2^a p>2B. Choose an **odd** speed (gcd=1) as anchor. Its inverse modulo
M is a unit; scale all residues by this inverse so that the anchor is +1.
Grid coverage is invariant under common multiplication by a unit, independent
coordinate signs, and position permutations. At p, orient all eight classes
to 1,...,(p−1)/2 and sort; repeated classes are permitted.

Begin with class 1. At every node pick an uncovered k in [1,(p−1)/2] with
fewest allowed classes that cover k. Any full cover must choose one of
those alternatives. Branch on the first such member in ascending order,
excluding earlier siblings only afterwards. This enumerates all possible
subsets needed to cover p. Once coverage occurs, complete to eight
positions by enumerating any additional nondecreasing multiset of
classes (including already selected or previously excluded ones).
Every full multiset containing class 1 is reached. Sorting/deduplication
does not exclude a distinct multiset. The one-slot shortcut intersects
all outstanding time requirements.

Group lists by seven fixed coordinates (with the fixed anchor first)
and keep a set of allowed residues for the eighth. We choose a slot with
fewest exclusively covered times to defer: this is **only a choice of
coordinate order**, not a pruning criterion. For m→2m, lift each of the
six nonanchor fixed coordinates by either 0 or m, and lift every candidate
for the eighth by both values. Two choices that only permute equal
previous residues at fixed, nonanchor positions are equivalent. Discard
anything with fewer than two odd coordinates: if only one was odd, take
a 1/8-lonely time for the other seven halved even speeds by the known
seven-speed theorem; the two lifts differing by 1/2 keep them good, and
the odd speed cannot be bad at both. Once 8|2m, at least one coordinate
must be 0 mod 8 because of the grid time 1/8.

Even time numerators were already checked at the previous modulus, and
reflection reduces the new ones to odd t in [1,m]. If the anchor covers t,
it is already satisfied. For each of the six other fixed coordinates,
low and high lifts have phases differing by 1/2 at odd t; at most one can
be strictly bad. Direct bit masks give all 64 lift choices for which *none*
of the seven cover t. For each such choice intersect its eighth-coordinate
domain with residues strictly bad at t. Empty domains are impossible.
All odd t are visited (coprime scheduling step) unless emptiness has
already been proved. Thus every lift that could come from a counterexample
is preserved.

At 8p we may rechoose the deferred slot, then choose a unit anchor among
the other seven. This always exists (at least two odds, p-free). Normalize
via its inverse mod 8p, take unsigned representatives, and sort the six
remaining fixed coordinates. All lifts of this new layout are enumerated
with the anchor kept at 1: given any extension of the old representative
to M and an odd chosen anchor j, multiplying by its inverse mod M
achieves exactly such an extension. Taking a single lexicographically
minimal presentation is therefore safe, and grouping several independent
eighth-coordinate possibilities by shared first seven is an exact union.

When n²>3B², a vanished signed triple modulo n is impossible: in actual
coordinates the corresponding signed form is divisible by n, has absolute
value at most sqrt(3)B, and is nonzero by positivity and Schur-freeness.
The analogous two-coordinate test uses distinct positive speeds. This
screen is applied before testing all times if possible. At M>2B the actual speeds, up to signs/permutation, are
uniquely |d a_i|_M for some unit d mod M; d and −d agree. The program
enumerates these scales, enforces positivity, distinctness, gcd, norm and
Schur conditions, and directly checks if a good time exists. All endpoint
times with 8 v_i t≡±1 mod 8 in [0,1/2] suffice since the simultaneous
good set is closed, 0 is bad, and t↔1−t preserves goodness. All integer
products in grid calculations and squared norms use 64-bit arithmetic.

## Optional interval-sweep acceleration
In a nearly covered seven-coordinate projection, periods are short to
enumerate relative to the final denominator. Write each lifted fixed speed
mod 2m as ±c+jm where 0<c≤m/2 and j mod 2. At odd t its unsigned phase
agrees with c t/(2m)+j/2 up to sign. With n=2m the exact forbidden open
intervals for integer t have endpoints (8l−4j±1)n/(8c), l from 0 through
floor(c/2)+2 on 1≤t≤m. Convert these to integer odd-index intervals using
floor/ceiling, merge, and filter eighth residues on the complement. This is
an alternative to scanning every odd t, not a heuristic; sweeptest.cpp
compares it directly against full-grid evaluation on 1500 deterministically
seeded samples.

## Endgame
The 17 primes are 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
191, 193, 197, 211 and 223. Each must divide a speed. The product of any three
is at least 127*131*137 = 2279269 > B, so no speed is divisible by three of them
and eight speeds account for at most 16. This is a contradiction.

## Terminal statistic
In the logged prime exclusions, the number reaching the terminal integer checker is zero
(`leaf=0`). Thus the modular necessary conditions alone exclude every
candidate. No use of the endpoint/real-speed recovery code is needed in
these runs. `check_analytic.py` verifies the zero terminal counts.
