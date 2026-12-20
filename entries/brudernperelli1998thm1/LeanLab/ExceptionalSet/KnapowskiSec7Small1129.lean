module

public import LeanLab.ExceptionalSet.KnapowskiSections78_1129
public import LeanLab.Ricci1937.CPrimeSums

/-!
Knapowski section 7, the small pieces of `KnapowskiSections78_1129`.

Source: S. Knapowski, On Linnik's theorem concerning exceptional L-zeros,
Publ. Math. Debrecen 9 (1962) 168 to 178, page 176.

Contents.
* `primePow_fiber_sum_le1129`, PROVED: for one prime `p`, the sum of `1/n` over
  any finite set of powers of `p` that are all at least `L` is at most `2 / L`.
* `two_mul_card_primeFactors_le1129`, PROVED: twice the number of prime
  divisors of `m` is at most `m`.
* `knapowski_ramified1129`, PROVED: the statement of the parent's EASY piece
  `leaf_knapowski_ramified_1129`, exactly as typed there, with `K = 1`.
  Screened first: the sum is a finite sum over `Finset.Icc`, empty when
  `b < a`, and the bound holds for every `X ≥ m ≥ 1`. The statement is TRUE as
  written.
* `knapowski_sections7to8_of_two1129`, PROVED: the parent assembly with the
  ramified piece supplied. CONDITIONAL ON the two remaining pieces.
* `sum_inv_sq_le1129`, PROVED: the sum of `1/p^2` over `2 ≤ p ≤ N` is at most
  `1 - 1/N`.
* `knapowski_c35_1129`, PROVED: the statement of the parent's MEDIUM piece
  `leaf_knapowski_c35_1129`, exactly as typed there, with `C = 2 b / a + 2` and
  `K = 4`. Input: the lab's weak Mertens bound
  `LeanLab.Ricci1937.ricci_prime_block_reciprocals`, itself proved from
  factorials and a Chebyshev bound.
* `knapowski_sections7to8_of_one1129`, PROVED: the parent assembly with both
  small pieces supplied. CONDITIONAL ON the one remaining piece, the HARD step
  from display (7.2) to display (2.1), `leaf_knapowski_display72_to_21_1129`.

AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

/-- For `p ≥ 2` and `L > 0`: the sum of `1/n` over a finite set of powers of
`p`, each at least `L`, is at most `2 / L`. A geometric tail.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem primePow_fiber_sum_le1129 (p : ℕ) (hp : 2 ≤ p) (L : ℝ) (hL : 0 < L)
    (T : Finset ℕ) (hT : ∀ n ∈ T, L ≤ (n : ℝ) ∧ ∃ j : ℕ, n = p ^ j) :
    ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 / L := by
  classical
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hex : ∃ j : ℕ, L ≤ (p : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt L hp1
    exact ⟨j, hj.le⟩
  set j0 := Nat.find hex with hj0
  have hj0L : L ≤ (p : ℝ) ^ j0 := Nat.find_spec hex
  have hsub : T ⊆ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)) := by
    intro n hn
    obtain ⟨hLn, j, rfl⟩ := hT n hn
    have hj : j0 ≤ j := Nat.find_min' hex (by exact_mod_cast hLn)
    have h1 : j < p ^ j := Nat.lt_pow_self hp
    have h2 : p ^ j ≤ T.sup id := Finset.le_sup (f := id) hn
    rw [Finset.mem_image]
    refine ⟨j - j0, Finset.mem_range.mpr (by omega), ?_⟩
    congr 1; omega
  have hinj : ∀ x ∈ Finset.range (T.sup id + 1), ∀ y ∈ Finset.range (T.sup id + 1),
      p ^ (j0 + x) = p ^ (j0 + y) → x = y := by
    intro x _ y _ h
    have := Nat.pow_right_injective hp h
    omega
  calc ∑ n ∈ T, 1 / (n : ℝ)
      ≤ ∑ n ∈ (Finset.range (T.sup id + 1)).image (fun i => p ^ (j0 + i)), 1 / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ i ∈ Finset.range (T.sup id + 1), 1 / ((p ^ (j0 + i) : ℕ) : ℝ) :=
        Finset.sum_image hinj
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), 1 / L * (1 / 2 : ℝ) ^ i := by
        apply Finset.sum_le_sum
        intro i _
        have h2i : (2 : ℝ) ^ i ≤ (p : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hp2 i
        have h2pos : (0 : ℝ) < 2 ^ i := by positivity
        have e : ((p ^ (j0 + i) : ℕ) : ℝ) = (p : ℝ) ^ j0 * (p : ℝ) ^ i := by
          push_cast; rw [pow_add]
        have h3 : L * 2 ^ i ≤ (p : ℝ) ^ j0 * (p : ℝ) ^ i :=
          mul_le_mul hj0L h2i h2pos.le (by positivity)
        rw [e, one_div_pow, one_div_mul_one_div]
        exact one_div_le_one_div_of_le (by positivity) h3
    _ = 1 / L * ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ 1 / L * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 2 / L := by ring

/-- Twice the number of prime divisors of `m ≥ 1` is at most `m`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem two_mul_card_primeFactors_le1129 (m : ℕ) (hm : m ≠ 0) :
    2 * m.primeFactors.card ≤ m := by
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have h3 : ∀ c : ℕ, 2 * c ≤ 2 ^ c := by
    intro c
    cases c with
    | zero => simp
    | succ k =>
      have := Nat.lt_two_pow_self (n := k)
      rw [pow_succ]; omega
  exact (h3 _).trans (h1.trans h2)

open scoped Classical in
/-- The parent's EASY piece, PROVED exactly as typed there, with `K = 1`: for
`1 ≤ m ≤ X` and `a ≥ 6` the sum of `1/n` over the prime powers `n ≥ X^a` with
`χ₁(n) = 0` is at most `X^(-5)`. AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_ramified1129 : leaf_knapowski_ramified_1129_statement := by
  intro a ha
  refine ⟨1, ?_⟩
  intro m hm0 χ₁ b X hK hX
  have hm : m ≠ 0 := NeZero.ne m
  have hX1 : (1 : ℝ) ≤ X := hK.trans hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hL : 0 < X ^ a := Real.rpow_pos_of_pos hX0 _
  set S := (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0) with hS
  have hmaps : ∀ n ∈ S, n.minFac ∈ m.primeFactors := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨_, hpp, hχ⟩ := hn
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
    rw [hp'.pow_minFac hk.ne']
    have hnu : ¬ IsUnit (((p ^ k : ℕ) : ℕ) : ZMod m) := by
      intro hu
      exact (hu.map χ₁).ne_zero hχ
    rw [ZMod.isUnit_iff_coprime] at hnu
    have hnc : ¬ Nat.Coprime p m := fun h => hnu (Nat.Coprime.pow_left k h)
    rw [hp'.coprime_iff_not_dvd, not_not] at hnc
    exact Nat.mem_primeFactors.mpr ⟨hp', hnc, hm⟩
  have hfib : ∀ p ∈ m.primeFactors,
      ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / X ^ a := by
    intro p hp
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    apply primePow_fiber_sum_le1129 p hp'.two_le (X ^ a) hL
    intro n hn
    rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hlo, _⟩, hpp, _⟩, hmf⟩ := hn
    refine ⟨Nat.ceil_le.mp hlo, ?_⟩
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    exact ⟨k, by rw [hmf]⟩
  have hcard : (2 : ℝ) * (m.primeFactors.card : ℝ) ≤ X := by
    have : ((2 * m.primeFactors.card : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast two_mul_card_primeFactors_le1129 m hm
    push_cast at this
    linarith
  calc ∑ n ∈ S, 1 / (n : ℝ)
      = ∑ p ∈ m.primeFactors, ∑ n ∈ S.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ _p ∈ m.primeFactors, 2 / X ^ a := Finset.sum_le_sum hfib
    _ = (2 * (m.primeFactors.card : ℝ)) / X ^ a := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ X / X ^ a := div_le_div_of_nonneg_right hcard hL.le
    _ = X ^ (1 - a) := by
        rw [Real.rpow_sub hX0, Real.rpow_one]
    _ ≤ X ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)

/-- The sum of `1/p^2` over `2 ≤ p ≤ N` is at most `1 - 1/N`. Telescoping.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem sum_inv_sq_le1129 (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 ≤ 1 - 1 / (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h : 1 / (((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hn0.ne' (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The parent's MEDIUM piece, PROVED exactly as typed there, with
`C = 2 b / a + 2` and `K = 4`. The primes of the range are bounded by the lab's
weak Mertens bound `LeanLab.Ricci1937.ricci_prime_block_reciprocals`; the
higher prime powers by `2 / p^2` for each `p`.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_c35_1129 : leaf_knapowski_c35_1129_statement := by
  classical
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨2 * b / a + 2, 4, by positivity, ?_⟩
  intro X hX
  have hX0 : (0 : ℝ) < X := by linarith
  have hX1 : (1 : ℝ) ≤ X := by linarith
  set N := ⌊X ^ b⌋₊ with hNdef
  set S := (Finset.Icc ⌈X ^ a⌉₊ N).filter IsPrimePow with hS
  have hXb0 : 0 ≤ X ^ b := Real.rpow_nonneg hX0.le _
  have hN4 : 4 ≤ N := by
    apply Nat.le_floor
    have : X ^ (1 : ℝ) ≤ X ^ b := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    rw [Real.rpow_one] at this
    push_cast; linarith
  have hNX : (N : ℝ) ≤ X ^ b := Nat.floor_le hXb0
  -- the primes
  have hprimes : ∑ p ∈ S.filter Nat.Prime, (1 : ℝ) / p ≤ 2 / (a / b) := by
    apply LeanLab.Ricci1937.ricci_prime_block_reciprocals N hN4 _ _ (div_pos ha0 hb0)
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      have h1 : X ^ a ≤ (p : ℝ) := Nat.ceil_le.mp hp.1.1.1
      have h2 : (N : ℝ) ^ (a / b) ≤ (X ^ b) ^ (a / b) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hNX (by positivity)
      rw [← Real.rpow_mul hX0.le, mul_div_cancel₀ a hb0.ne'] at h2
      linarith
    · intro p hp
      rw [Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Nat.mem_primesLE.mpr ⟨hp.1.1.2, hp.2⟩
  -- the higher prime powers
  set T := S.filter (fun n => ¬ Nat.Prime n) with hT
  have hmaps : ∀ n ∈ T, n.minFac ∈ Finset.Icc 2 N := by
    intro n hn
    rw [hT, Finset.mem_filter, hS, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨_, hnN⟩, hpp⟩, _⟩ := hn
    have h1 : n ≠ 1 := hpp.ne_one
    rw [Finset.mem_Icc]
    exact ⟨(Nat.minFac_prime h1).two_le, (Nat.minFac_le hpp.pos).trans hnN⟩
  have hfib : ∀ p ∈ Finset.Icc 2 N,
      ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) ≤ 2 / (p : ℝ) ^ 2 := by
    intro p hp
    rw [Finset.mem_Icc] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    apply primePow_fiber_sum_le1129 p hp.1 ((p : ℝ) ^ 2) (by positivity)
    intro n hn
    rw [Finset.mem_filter, hT, Finset.mem_filter, hS, Finset.mem_filter] at hn
    obtain ⟨⟨⟨_, hpp⟩, hnp⟩, hmf⟩ := hn
    obtain ⟨q, k, hq, hk, rfl⟩ := hpp
    have hq' : Nat.Prime q := Nat.prime_iff.mpr hq
    rw [hq'.pow_minFac hk.ne'] at hmf
    subst hmf
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this
        exact absurd (by simpa using hq') hnp
      · exact h
    refine ⟨?_, k, rfl⟩
    have : q ^ 2 ≤ q ^ k := Nat.pow_le_pow_right hq'.pos hk2
    exact_mod_cast this
  have hhigher : ∑ n ∈ T, 1 / (n : ℝ) ≤ 2 := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc ∑ n ∈ T, 1 / (n : ℝ)
        = ∑ p ∈ Finset.Icc 2 N, ∑ n ∈ T.filter (fun n => n.minFac = p), 1 / (n : ℝ) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ Finset.Icc 2 N, 2 / (p : ℝ) ^ 2 := Finset.sum_le_sum hfib
      _ = 2 * ∑ p ∈ Finset.Icc 2 N, 1 / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; congr 1; ext p; ring
      _ ≤ 2 * (1 - 1 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le1129 N (by omega)) (by norm_num)
      _ ≤ 2 := by
          have : 0 < 1 / (N : ℝ) := by positivity
          linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun n => 1 / (n : ℝ))
  have e : 2 / (a / b) = 2 * b / a := by field_simp
  rw [← hsplit]
  linarith

/-- Sections 7 and 8 with both small pieces supplied. CONDITIONAL ON the one
remaining piece, the HARD step from (7.2) to (2.1). The conclusion is
`type_of%` of the parent LEAF of sections 7 to 8.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_sections7to8_of_one1129
    (h21 : leaf_knapowski_display72_to_21_1129_statement) :
    leaf_knapowski_sections7to8_1129_statement :=
  knapowski_sections7to8_of_pieces1129 knapowski_c35_1129 knapowski_ramified1129 h21

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSec7Small1129
