# Schur-free eight-speed lonely runner theorem

Code, certificates and a conditional Lean proof for the following statement.

> Let `V` be a set of eight distinct positive integers with no three distinct elements
> `a,b,c` satisfying `a+b=c`. Then some real `t` keeps every `v t`, `v` in `V`, at distance at least
> `1/8` from the nearest integer.

This is the case `n = 8` of Conjecture 1.20 of Yi, Gill, Kim and Bu,
[arXiv:2610.40694v3](https://arxiv.org/abs/2610.40694v3), who prove `4 <= n <= 7` and check
`n = 8` up to height 256. It is **not** the general Lonely Runner Conjecture, whose bound
for eight speeds is `1/9`.

**Status: unreviewed.** This is a computer-assisted working manuscript
([`paper/short_proof.pdf`](paper/short_proof.pdf)). It has not been peer reviewed, and it
depends on classification theorems from the preprint above, which is itself unreviewed.

## The argument

1. **Norm bound.** A primitive counterexample has Euclidean norm below 1,797,374. This
   uses the classifications in arXiv:2610.40694v3 and an exact lattice computation.
2. **Mandatory primes.** For each of 17 primes, an exhaustive modular search shows that a
   counterexample below that norm has a speed divisible by the prime.
3. **Counting.** The product of any three of these primes exceeds the bound, so each speed
   takes at most two and eight speeds take at most 16. This contradicts 17.

A second solver reaches a contradiction at the same bound with 19 other primes.

## What is checked, and how

| Step | Where | Check |
|---|---|---|
| Classifications in the preprint | arXiv:2610.40694v3 | cited, **not re-proved here** |
| Rank-two enumeration used in step 1 | `checks/rank2_planes.cpp` | repeated from scratch |
| Lattice computation in step 1 | `norm_cutoff/` | two exact implementations |
| 17 searches in step 2 | `replay_independent/` | rerun and compared with the logs |
| 19 searches of the second solver | `final_prime_certificate/` | rerun and compared with the logs |
| Solver finds sets when Schur triples are allowed | `checks/control.py` | compared with brute force up to height 64 |
| Reductions around step 2, and step 3 | `lean/` | Lean 4, given the inputs below |

    python3 verify_all.py          # arithmetic and archived records, a few seconds
    python3 check_levels.py       # compare the 17 modulus chains with the Lean table
    python3 verify_all.py --full   # rebuild, rerun the searches and compare outputs

Running `replay_independent/check_analytic.py` alone reads the archived logs.
It does not validate stdout from a new solver invocation.

Needs Python 3.9 or later and a C++17 compiler. No other libraries are required.

## Lean

[`lean/LonelyRunner8.lean`](lean/LonelyRunner8.lean) proves `schurFree_lonely`, the theorem
above, from three explicit hypotheses:

- `NormBound`: step 1;
- `SevenSpeeds`: the Lonely Runner Conjecture for seven speeds
  (Rosenfeld, [arXiv:2509.14111](https://arxiv.org/abs/2509.14111));
- `SearchResults`: for each listed pair `(p,M)`, no single list satisfies
  `TerminalCover` at M and also at M/2 whenever `(M/2)^2 > 3 B^2`.

The extra level applies exactly to 191, 193, 197 and 211. A signed relation
modulo M/2 can disappear modulo M. The solver discards such a branch early
because a genuine bounded counterexample cannot have this relation at
either level. Every M/4 is below B. The revised Lean proof applies the
same lemma at each required level to the same primitive tuple. The checks
of the modulus chains are arithmetic checks only. Solver correctness and
the external mathematical inputs remain outside Lean.

The reduction to primitive sets, the two-odd-speeds lemma, the modular conditions and the
counting argument are proved, with no `sorry` and only the standard axioms. The three
hypotheses are **not** proved in Lean, so this is not a formal proof of the theorem.

With [elan](https://github.com/leanprover/elan) installed (Mathlib needs several GB):

    cd lean && lake exe cache get && lake build

## Layout

- `paper/`: LaTeX source and PDF.
- `norm_cutoff/`: exact lattice computation and its audit note.
- `replay_independent/`: the 17-prime solver, its logs and the exhaustiveness argument.
- `final_prime_certificate/`: the 19-prime solver and certificate.
- `checks/`: independent checks written for this repository.
- `compat/`: header shims so that the fingerprinted sources compile with clang.
- `lean/`: the conditional formal proof.

An earlier, longer proof with the cutoff 196,386 is not included.

## Scope and limitations

- **Dependence on a preprint:** The theorem relies on classification results in
  arXiv:2610.40694v3. They are cited, not re-proved here.
- **Lean verification scope:** Lean verifies the reduction and the counting argument, given
  the three hypotheses above. The norm bound and the searches are outside its scope.
- **Range:** Nothing is claimed about the general Lonely Runner Conjecture or about
  Schur-free sets of nine or more speeds.
- **No claims of priority or peer review:** This repository makes no claim regarding priority
  or peer-review status.

## Disclosure

OpenAI and Anthropic systems contributed substantially to the proof strategy,
mathematical arguments, code, Lean formalization, checks and manuscript.
The paper describes their roles. This work has not undergone human peer review.

## License

The code is under the [MIT license](LICENSE). The text in `paper/` is not covered by it.
