import Mathlib

/-!
# The Schur-free eight-speed theorem, conditional on three stated inputs

This file formalizes the elementary part of the proof: every step that is neither
the norm bound nor an exhaustive search. The main theorem `schurFree_lonely` has
three hypotheses, none of which is proved here:

* `NormBound`: a primitive counterexample has Euclidean norm below `1797374`
  (Section 2 of the paper, relying on arXiv:2610.40694v3);
* `SevenSpeeds`: the Lonely Runner Conjecture for seven speeds
  (Rosenfeld, arXiv:2509.14111);
* `SearchResults`: for each of 17 primes `p`, no list satisfies `TerminalCover` at
  the terminal modulus M and also at M/2 when (M/2)^2 > 3 B^2.
  The searches and their connection to this hypothesis are external.
-/

namespace LonelyRunner8

/-- Distance from a real number to the nearest integer. -/
noncomputable def distInt (x : ℝ) : ℝ := |x - round x|

/-- Some time keeps every speed at distance at least `1/8` from the integers. -/
def Lonely {n : ℕ} (v : Fin n → ℕ) : Prop :=
  ∃ t : ℝ, ∀ i, 1 / 8 ≤ distInt (t * v i)

/-- No speed is the sum of two others. -/
def SchurFree (v : Fin 8 → ℕ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → v i + v j ≠ v k

/-- A counterexample to the theorem. -/
structure Counterexample (v : Fin 8 → ℕ) : Prop where
  pos : ∀ i, 0 < v i
  inj : Function.Injective v
  schurFree : SchurFree v
  notLonely : ¬ Lonely v

/-- The speeds have no common factor. -/
def Primitive (v : Fin 8 → ℕ) : Prop := Finset.univ.gcd v = 1

/-- The norm cutoff. -/
def B : ℕ := 1797374

/-- `a / M` is at distance less than `1/8` from the integers. -/
def Bad (M a : ℕ) : Prop := 8 * min (a % M) (M - a % M) < M

/-- Necessary conditions at one tested modulus `M` for the prime `p`. All conditions depend only on the residues modulo `M`. -/
structure TerminalCover (p M : ℕ) (x : Fin 8 → ℕ) : Prop where
  free : ∀ i, ¬ p ∣ x i
  twoOdd : ∃ i j, i ≠ j ∧ Odd (x i) ∧ Odd (x j)
  cover : ∀ t : ℕ, ∃ i, Bad M (t * x i)
  noPair : ∀ i j, i ≠ j →
    ¬ (M : ℤ) ∣ x i + x j ∧ ¬ (M : ℤ) ∣ x i - x j
  noTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    ¬ (M : ℤ) ∣ x i + x j + x k ∧ ¬ (M : ℤ) ∣ x i + x j - x k

/-- The 17 primes with their terminal moduli, as in the table of the paper. -/
def table : List (ℕ × ℕ) :=
  [(127, 4161536), (131, 4292608), (137, 4489216), (139, 4554752), (149, 4882432),
   (151, 4947968), (157, 5144576), (163, 5341184), (167, 5472256), (173, 5668864),
   (179, 5865472), (181, 5931008), (191, 6258688), (193, 6324224), (197, 6455296),
   (211, 6914048), (223, 3653632)]

/-- Input 1: the norm bound for primitive counterexamples. -/
def NormBound : Prop :=
  ∀ v, Counterexample v → Primitive v → ∑ i, v i ^ 2 < B ^ 2

/-- Input 2: the Lonely Runner Conjecture for seven speeds. -/
def SevenSpeeds : Prop :=
  ∀ w : Fin 7 → ℕ, (∀ i, 0 < w i) → Function.Injective w → Lonely w

/-- Input 3: exclude a simultaneous cover at every level where the search
uses the signed-relation test. For these 17 pairs, M/4 is already below B.
The same x is used at both levels, so the reductions are compatible. -/
def SearchResults : Prop :=
  ∀ q ∈ table, ¬ ∃ x, TerminalCover q.1 q.2 x ∧
    (3 * B ^ 2 < (q.2 / 2) ^ 2 → TerminalCover q.1 (q.2 / 2) x)

/-! ### Distance to the nearest integer -/

lemma distInt_le (x : ℝ) (n : ℤ) : distInt x ≤ |x - n| := round_le x n

lemma distInt_add_natCast (x : ℝ) (n : ℕ) : distInt (x + n) = distInt x := by
  unfold distInt
  rw [round_add_natCast]
  push_cast
  congr 1
  ring

/-- Moving by one half turns a bad position into a good one. -/
lemma distInt_add_half {x : ℝ} (h : distInt x < 1 / 8) : 1 / 8 ≤ distInt (x + 1 / 2) := by
  unfold distInt at *
  set n := round (x + 1 / 2)
  set r := round x
  have hz : (1 : ℝ) / 2 ≤ |((r - n : ℤ) : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 (r - n) with h0 | h0
    · have : (0 : ℝ) ≤ ((r - n : ℤ) : ℝ) := by exact_mod_cast h0
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have : ((r - n : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
      rw [abs_of_nonpos (by linarith)]
      linarith
  have key : ((r - n : ℤ) : ℝ) + 1 / 2 = (x + 1 / 2 - n) - (x - r) := by
    push_cast
    ring
  rw [key] at hz
  have := abs_sub (x + 1 / 2 - (n : ℝ)) (x - r)
  linarith

/-- Being bad modulo `M` is the statement `distInt (a / M) < 1 / 8`. -/
lemma bad_of_distInt {M a : ℕ} (hM : 0 < M) (h : distInt ((a : ℝ) / M) < 1 / 8) :
    Bad M a := by
  unfold distInt at h
  rw [abs_sub_round_div_natCast_eq] at h
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_lt_iff₀ hM'] at h
  have h8 : (8 : ℝ) * ((min (a % M) (M - a % M) : ℕ) : ℝ) < M := by linarith
  unfold Bad
  exact_mod_cast h8

/-! ### Properties of counterexamples -/

lemma Counterexample.exists_bad {v : Fin 8 → ℕ} (h : Counterexample v) (t : ℝ) :
    ∃ i, distInt (t * v i) < 1 / 8 := by
  by_contra hc
  push Not at hc
  exact h.notLonely ⟨t, hc⟩

/-- Dividing by the greatest common divisor gives a primitive counterexample. -/
lemma Counterexample.exists_primitive {v : Fin 8 → ℕ} (h : Counterexample v) :
    ∃ w, Counterexample w ∧ Primitive w := by
  set g := Finset.univ.gcd v with hg
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos (hdvd 0) (h.pos 0)
  have hmul : ∀ i, g * (v i / g) = v i := fun i => Nat.mul_div_cancel' (hdvd i)
  refine ⟨fun i => v i / g, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact Nat.div_pos (Nat.le_of_dvd (h.pos i) (hdvd i)) hg0
  · intro i j hij
    apply h.inj
    have hij' : v i / g = v j / g := hij
    rw [← hmul i, ← hmul j, hij']
  · intro i j k hij hik hjk hs
    apply h.schurFree i j k hij hik hjk
    have hs' : v i / g + v j / g = v k / g := hs
    rw [← hmul i, ← hmul j, ← hmul k, ← hs']
    ring
  · rintro ⟨t, ht⟩
    apply h.notLonely
    refine ⟨t / g, fun i => ?_⟩
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hvi : ((v i : ℕ) : ℝ) = g * ((v i / g : ℕ) : ℝ) := by exact_mod_cast (hmul i).symm
    have : t / g * (v i : ℝ) = t * ((v i / g : ℕ) : ℝ) := by
      rw [hvi]
      field_simp
    rw [this]
    exact ht i
  · exact Finset.gcd_div_eq_one (Finset.mem_univ (0 : Fin 8)) (h.pos 0).ne'

/-- A primitive counterexample has at least two odd speeds. -/
lemma Counterexample.two_odd {v : Fin 8 → ℕ} (h : Counterexample v) (hp : Primitive v)
    (h7 : SevenSpeeds) : ∃ i j, i ≠ j ∧ Odd (v i) ∧ Odd (v j) := by
  by_contra hc
  push Not at hc
  obtain ⟨k, hk⟩ : ∃ k, Odd (v k) := by
    by_contra hn
    push Not at hn
    have h2 : 2 ∣ Finset.univ.gcd v :=
      Finset.dvd_gcd fun i _ => (hn i).two_dvd
    rw [hp] at h2
    omega
  have heven : ∀ i, 2 * (v (k.succAbove i) / 2) = v (k.succAbove i) := fun i =>
    Nat.mul_div_cancel' (hc k _ (Fin.succAbove_ne k i).symm hk).two_dvd
  obtain ⟨s, hs⟩ := h7 (fun i => v (k.succAbove i) / 2)
    (fun i => by have := heven i; have := h.pos (k.succAbove i); omega)
    (fun i j hij => by
      have hij' : v (k.succAbove i) / 2 = v (k.succAbove j) / 2 := hij
      apply Fin.succAbove_right_injective (p := k)
      apply h.inj
      rw [← heven i, ← heven j, hij'])
  have hcast : ∀ i, (v (k.succAbove i) : ℝ) = 2 * ((v (k.succAbove i) / 2 : ℕ) : ℝ) :=
    fun i => by exact_mod_cast (heven i).symm
  apply h.notLonely
  by_cases hgood : 1 / 8 ≤ distInt (s / 2 * v k)
  · refine ⟨s / 2, fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · exact hgood
    · have : s / 2 * (v (k.succAbove j) : ℝ) = s * ((v (k.succAbove j) / 2 : ℕ) : ℝ) := by
        rw [hcast j]
        ring
      rw [this]
      exact hs j
  · refine ⟨s / 2 + 1 / 2, fun i => ?_⟩
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · obtain ⟨m, hm⟩ := hk
      have : (s / 2 + 1 / 2) * (v i : ℝ) = s / 2 * v i + 1 / 2 + (m : ℕ) := by
        rw [hm]
        push_cast
        ring
      rw [this, distInt_add_natCast]
      exact distInt_add_half (not_le.mp hgood)
    · have : (s / 2 + 1 / 2) * (v (k.succAbove j) : ℝ) =
          s * ((v (k.succAbove j) / 2 : ℕ) : ℝ) + (v (k.succAbove j) / 2 : ℕ) := by
        rw [hcast j]
        ring
      rw [this, distInt_add_natCast]
      exact hs j

/-- A nonzero integer of absolute value below `M` is not divisible by `M`. -/
lemma not_dvd_of_sq_lt {M : ℕ} {z : ℤ} (hz : z ≠ 0) (h : z ^ 2 < (M : ℤ) ^ 2) :
    ¬ (M : ℤ) ∣ z := by
  intro hd
  have h1 : |z| < |(M : ℤ)| := sq_lt_sq.mp h
  rw [Nat.abs_cast] at h1
  exact hz (Int.eq_zero_of_abs_lt_dvd hd h1)

/-- A primitive counterexample below the cutoff with no multiple of `p` gives a
residue list of the kind excluded by the search. -/
lemma Counterexample.terminalCover {v : Fin 8 → ℕ} (h : Counterexample v)
    (hp : Primitive v) (h7 : SevenSpeeds) (hB : ∑ i, v i ^ 2 < B ^ 2) {p M : ℕ}
    (hM : 3 * B ^ 2 < M ^ 2) (hfree : ∀ i, ¬ p ∣ v i) : TerminalCover p M v := by
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h0
    · simp at hM
    · exact h0
  have hMZ : 3 * (B : ℤ) ^ 2 < (M : ℤ) ^ 2 := by exact_mod_cast hM
  have hpos : ∀ i, (0 : ℤ) < v i := fun i => by exact_mod_cast h.pos i
  have hpair : ∀ i j, i ≠ j → (v i : ℤ) ^ 2 + (v j : ℤ) ^ 2 < (B : ℤ) ^ 2 := by
    intro i j hij
    have : ∑ l ∈ ({i, j} : Finset (Fin 8)), v l ^ 2 ≤ ∑ l, v l ^ 2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hij] at this
    exact_mod_cast lt_of_le_of_lt this hB
  have htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (v i : ℤ) ^ 2 + (v j : ℤ) ^ 2 + (v k : ℤ) ^ 2 < (B : ℤ) ^ 2 := by
    intro i j k hij hik hjk
    have : ∑ l ∈ ({i, j, k} : Finset (Fin 8)), v l ^ 2 ≤ ∑ l, v l ^ 2 :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at this
    have h' := lt_of_le_of_lt this hB
    zify at h'
    linarith
  refine ⟨hfree, h.two_odd hp h7, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨i, hi⟩ := h.exists_bad ((t : ℝ) / M)
    refine ⟨i, bad_of_distInt hM0 ?_⟩
    have : ((t * v i : ℕ) : ℝ) / M = (t : ℝ) / M * v i := by
      push_cast
      ring
    rw [this]
    exact hi
  · intro i j hij
    have hs := hpair i j hij
    have hne : (v i : ℤ) ≠ v j := by exact_mod_cast fun e => hij (h.inj e)
    refine ⟨not_dvd_of_sq_lt ?_ ?_, not_dvd_of_sq_lt (sub_ne_zero.mpr hne) ?_⟩
    · have := hpos i; have := hpos j; omega
    · nlinarith [sq_nonneg ((v i : ℤ) - v j)]
    · nlinarith [sq_nonneg ((v i : ℤ) + v j)]
  · intro i j k hij hik hjk
    have hs := htriple i j k hij hik hjk
    have hne : (v i : ℤ) + v j ≠ v k := by exact_mod_cast h.schurFree i j k hij hik hjk
    refine ⟨not_dvd_of_sq_lt ?_ ?_, not_dvd_of_sq_lt (sub_ne_zero.mpr hne) ?_⟩
    · have := hpos i; have := hpos j; have := hpos k; omega
    · nlinarith [sq_nonneg ((v i : ℤ) - v j), sq_nonneg ((v i : ℤ) - v k),
        sq_nonneg ((v j : ℤ) - v k)]
    · nlinarith [sq_nonneg ((v i : ℤ) - v j), sq_nonneg ((v i : ℤ) + v k),
        sq_nonneg ((v j : ℤ) + v k)]

/-! ### The counting contradiction -/

/-- The 17 mandatory primes. -/
def primes : Finset ℕ :=
  {127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223}

lemma card_primes : primes.card = 17 := by decide

lemma prime_of_mem {p : ℕ} (hp : p ∈ primes) : p.Prime := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma ge_of_mem {p : ℕ} (hp : p ∈ primes) : 127 ≤ p := by
  revert p
  decide

/-- Every prime in the list has a table entry with a large enough modulus. -/
lemma exists_table {p : ℕ} (hp : p ∈ primes) :
    ∃ M, (p, M) ∈ table ∧ 3 * B ^ 2 < M ^ 2 := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [table, B]

/-- Eight numbers below the cutoff cannot account for 17 primes that are at least `127`:
one of them would have three such prime factors, and `127 ^ 3 > B`. -/
theorem not_all_divide {v : Fin 8 → ℕ} (hpos : ∀ i, 0 < v i) (hB : ∑ i, v i ^ 2 < B ^ 2)
    (hdiv : ∀ p ∈ primes, ∃ i, p ∣ v i) : False := by
  classical
  choose! f hf using hdiv
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := primes) (t := (Finset.univ : Finset (Fin 8))) (f := f) (n := 2)
    (fun _ _ => Finset.mem_univ _) (by rw [card_primes]; decide)
  set S := primes.filter (fun p => f p = i) with hS
  have hmem : ∀ p ∈ S, p ∈ primes ∧ f p = i := fun p hp => by simpa [hS] using hp
  have hprod : ∏ p ∈ S, p ∣ v i :=
    Finset.prod_primes_dvd _ (fun p hp => (prime_of_mem (hmem p hp).1).prime)
      (fun p hp => (hmem p hp).2 ▸ hf p (hmem p hp).1)
  have hlow : 127 ^ S.card ≤ ∏ p ∈ S, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => ge_of_mem (hmem p hp).1
  have h3 : 127 ^ 3 ≤ 127 ^ S.card := Nat.pow_le_pow_right (by norm_num) hi
  have hv : 127 ^ 3 ≤ v i := (h3.trans hlow).trans (Nat.le_of_dvd (hpos i) hprod)
  have hi2 : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : v i < B := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) (lt_of_le_of_lt hi2 hB)
  unfold B at hlt
  omega

/-- **Main theorem, conditional on the three inputs.** Eight distinct positive integer
speeds, none of which is the sum of two others, have a time at which every speed is at
distance at least `1/8` from the integers. -/
theorem schurFree_lonely (hN : NormBound) (h7 : SevenSpeeds) (hS : SearchResults)
    (v : Fin 8 → ℕ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
    (hschur : SchurFree v) : Lonely v := by
  by_contra hnot
  obtain ⟨w, hw, hprim⟩ :=
    Counterexample.exists_primitive ⟨hpos, hinj, hschur, hnot⟩
  have hB := hN w hw hprim
  refine not_all_divide hw.pos hB fun p hp => ?_
  by_contra hfree
  push Not at hfree
  obtain ⟨M, hmem, hM⟩ := exists_table hp
  apply hS (p, M) hmem
  refine ⟨w, hw.terminalCover hprim h7 hB hM hfree, ?_⟩
  intro hhalf
  exact hw.terminalCover hprim h7 hB hhalf hfree

end LonelyRunner8

#print axioms LonelyRunner8.schurFree_lonely
