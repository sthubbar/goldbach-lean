module

public import Mathlib
public import LeanLab.GoldbachGaps.Goldston1990MainFacts
public import LeanLab.GoldbachGaps.DecompJ205
public import LeanLab.SchnirelmannGoldbach.S1.Final

/-!
# Corollary 1 from the trapezoid averages

Ported from the lab file of the same name, only the declarations that are used.
-/

@[expose] public section

namespace LeanLab.GoldbachGaps.Feed1122Cor1
open Real Finset Filter Topology
open LeanLab.GoldbachGaps.Goldston1990

lemma rg_eq_sum (n : ℕ) :
    (rg n : ℝ) = ∑ p ∈ range n, if p.Prime ∧ (n - p).Prime then (1 : ℝ) else 0 := by
  unfold rg; rw [← sum_boole]

lemma Rg_le_rg {n M : ℕ} (hn : n ≤ M) : Rg n ≤ rg n * Real.log M ^ 2 := by
  rw [rg_eq_sum, sum_mul]
  unfold Rg
  apply sum_le_sum; intro p hp
  have hp' := mem_range.mp hp
  split_ifs with h
  · rw [one_mul, sq]
    have h1 : Real.log p ≤ Real.log M :=
      Real.log_le_log (by exact_mod_cast h.1.pos) (by exact_mod_cast (by omega : p ≤ M))
    have h2 : Real.log ((n - p : ℕ) : ℝ) ≤ Real.log M :=
      Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast (by omega : n - p ≤ M))
    have h3 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have h4 : 0 ≤ Real.log ((n - p : ℕ) : ℝ) := Real.log_natCast_nonneg _
    exact mul_le_mul h1 h2 h4 (le_trans h3 h1)
  · simp

lemma card_small_le (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (((range n).filter (fun p : ℕ => (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y)).card : ℝ) ≤ 2 * (y + 1) := by
  have hsub : (range n).filter (fun p : ℕ => (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y) ⊆
      range ⌈y⌉₊ ∪ (range ⌈y⌉₊).image (fun q : ℕ => n - q) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    simp only [mem_union, mem_range, mem_image]
    rcases hp.2 with h | h
    · left; exact Nat.lt_ceil.mpr h
    · right; exact ⟨n - p, Nat.lt_ceil.mpr h, by omega⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hi := card_image_le (s := range ⌈y⌉₊) (f := fun q => n - q)
  rw [card_range] at hc hi
  have : ((range n).filter (fun p : ℕ => (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y)).card ≤ 2 * ⌈y⌉₊ := by
    omega
  have hce : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
  have : (((range n).filter (fun p : ℕ => (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y)).card : ℝ) ≤
      2 * (⌈y⌉₊ : ℝ) := by exact_mod_cast this
  linarith

lemma rg_le_Rg (n : ℕ) {y : ℝ} (hy : 1 < y) :
    (rg n : ℝ) ≤ Rg n / Real.log y ^ 2 + 2 * (y + 1) := by
  have hL : 0 < Real.log y := Real.log_pos hy
  have hL2 : 0 < Real.log y ^ 2 := by positivity
  have hpt : ∀ p ∈ range n, (if p.Prime ∧ (n - p).Prime then (1 : ℝ) else 0) ≤
      (if p.Prime ∧ (n - p).Prime then Real.log p * Real.log ((n - p : ℕ) : ℝ) else 0) /
        Real.log y ^ 2 + (if (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y then 1 else 0) := by
    intro p _
    by_cases hP : p.Prime ∧ (n - p).Prime
    · rw [if_pos hP, if_pos hP]
      by_cases hs : (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y
      · rw [if_pos hs]
        have : 0 ≤ Real.log p * Real.log ((n - p : ℕ) : ℝ) / Real.log y ^ 2 := by
          apply div_nonneg _ hL2.le
          exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
        linarith
      · rw [if_neg hs, add_zero, le_div_iff₀ hL2, one_mul, sq]
        push_neg at hs
        have h1 := Real.log_le_log (by linarith) hs.1
        have h2 := Real.log_le_log (by linarith) hs.2
        exact mul_le_mul h1 h2 hL.le (le_trans hL.le h1)
    · rw [if_neg hP, if_neg hP, zero_div, zero_add]
      split_ifs <;> norm_num
  rw [rg_eq_sum]
  calc ∑ p ∈ range n, (if p.Prime ∧ (n - p).Prime then (1 : ℝ) else 0)
      ≤ ∑ p ∈ range n, ((if p.Prime ∧ (n - p).Prime then
          Real.log p * Real.log ((n - p : ℕ) : ℝ) else 0) / Real.log y ^ 2 +
          (if (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y then 1 else 0)) := sum_le_sum hpt
    _ = Rg n / Real.log y ^ 2 +
          (((range n).filter (fun p : ℕ => (p : ℝ) < y ∨ ((n - p : ℕ) : ℝ) < y)).card : ℝ) := by
        rw [sum_add_distrib, ← sum_div, sum_boole]; rfl
    _ ≤ Rg n / Real.log y ^ 2 + 2 * (y + 1) := by
        have := card_small_le n (show 0 ≤ y by linarith); linarith

private lemma rg_eq_r (n : ℕ) : rg n = LeanLab.SchnirelmannGoldbach.r n := rfl

/-- The sieve bound gives a pointwise bound for the weighted Goldbach sum. -/
private lemma Rg_le_singProd_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      Rg n ≤ C * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
  obtain ⟨C, hC⟩ := LeanLab.SchnirelmannGoldbach.S1u_holds
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL2 : 0 < Real.log (n : ℝ) ^ 2 := by positivity
  have hsp : 0 ≤ LeanLab.SchnirelmannGoldbach.singProd n :=
    LeanLab.SchnirelmannGoldbach.singProd_nonneg n
  have hC' := hC n hn n (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hmul : C * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n ≤
      max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by
    have hle : C ≤ max C 1 := le_max_left _ _
    have hX : 0 ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by
      positivity
    calc C * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n
        = C * ((n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n) := by ring
      _ ≤ max C 1 * ((n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n) :=
          mul_le_mul_of_nonneg_right hle hX
      _ = max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by ring
  have hr : (LeanLab.SchnirelmannGoldbach.r n : ℝ) ≤
      max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n :=
    hC'.trans hmul
  have hRg := Rg_le_rg (n := n) (M := n) le_rfl
  rw [rg_eq_r] at hRg
  calc Rg n ≤ (LeanLab.SchnirelmannGoldbach.r n : ℝ) * Real.log (n : ℝ) ^ 2 := hRg
    _ ≤ (max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 *
          LeanLab.SchnirelmannGoldbach.singProd n) * Real.log (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hr hL2.le
    _ = max C 1 * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
        field_simp

/-- Multiples of `d` in an interval of length `K + 1` at most `(K + 1) / d + 1`. -/
private lemma card_dvd_Icc_le (N K d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    (((Icc N (N + K)).filter (fun n => d ∣ n)).card : ℝ) ≤ (K + 1) / d + 1 := by
  have hU : (Ioc 0 (N + K)).filter (fun n => d ∣ n)
      = (Ioc 0 (N - 1)).filter (fun n => d ∣ n) ∪ (Icc N (N + K)).filter (fun n => d ∣ n) := by
    ext n; simp only [mem_filter, mem_union, mem_Ioc, mem_Icc]; omega
  have hdisj : Disjoint ((Ioc 0 (N - 1)).filter (fun n => d ∣ n))
      ((Icc N (N + K)).filter (fun n => d ∣ n)) :=
    Finset.disjoint_left.mpr (fun n h1 h2 => by
      simp only [mem_filter, mem_Ioc, mem_Icc] at h1 h2; omega)
  have hc := card_union_of_disjoint hdisj
  rw [← hU, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hc
  have hC : #{n ∈ Icc N (N + K) | d ∣ n} = (N + K) / d - (N - 1) / d := by omega
  rw [hC]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hle : (N - 1) / d ≤ (N + K) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have h1 : ((N + K) / d : ℕ) ≤ ((N + K : ℕ) : ℝ) / d := Nat.cast_div_le
  have h2 : ((N - 1 : ℕ) : ℝ) / d - 1 < ((N - 1) / d : ℕ) := by
    have := Nat.lt_div_mul_add (a := N - 1) hd
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']
    have : ((N - 1 : ℕ) : ℝ) < (((N - 1) / d : ℕ) : ℝ) * d + d := by
      have h := Nat.lt_div_mul_add (a := N - 1) hd
      exact_mod_cast h
    linarith
  have h3 : ((N + K : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) + (K + 1) := by
    push_cast [Nat.cast_sub hN]; ring
  rw [h3, add_div] at h1
  linarith

/-- Telescoping product `∏_{m=2}^{Y} (1 + 1/m) = (Y + 1)/2`. -/
private lemma prod_Icc_two_one_add_inv (Y : ℕ) (hY : 2 ≤ Y) :
    ∏ m ∈ Icc 2 Y, (1 + 1 / (m : ℝ)) = ((Y : ℝ) + 1) / 2 := by
  induction Y, hY using Nat.le_induction with
  | base => norm_num
  | succ Y hY ih =>
      rw [Finset.prod_Icc_succ_top (show 2 ≤ Y + 1 by omega), ih]
      have hY0 : (Y : ℝ) ≠ 0 := by exact_mod_cast (show Y ≠ 0 by omega)
      have hY1 : (Y : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp

/-- The prime product `∏_{p ≤ Y} (1 + 1/p) ≤ (Y + 1)/2`. -/
private lemma prod_one_add_inv_primesLE_le (Y : ℕ) (hY : 2 ≤ Y) :
    ∏ p ∈ Nat.primesLE Y, (1 + 1 / (p : ℝ)) ≤ ((Y : ℝ) + 1) / 2 := by
  have hsub : Nat.primesLE Y ⊆ Icc 2 Y := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    simp only [mem_Icc]
    exact ⟨hp.2.two_le, hp.1⟩
  have hle := Finset.prod_le_prod_of_subset_of_one_le₀ (f := fun p : ℕ => 1 + 1 / (p : ℝ)) hsub
    (fun p hp => by
      have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
    (fun p hp hnot => by
      have hp2 : 2 ≤ p := (mem_Icc.mp hp).1
      have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      linarith)
  exact hle.trans_eq (prod_Icc_two_one_add_inv Y hY)

/-- The squared prime product `∏_{p ≤ Y} (1 + 1/p²) ≤ 3`. -/
private lemma prod_one_add_inv_sq_primesLE_le (Y : ℕ) :
    ∏ p ∈ Nat.primesLE Y, (1 + (1 / (p : ℝ)) ^ 2) ≤ 3 := by
  have hsum : ∑ p ∈ Nat.primesLE Y, (1 / (p : ℝ)) ^ 2 ≤ 1 := by
    have hsub : Nat.primesLE Y ⊆ Ioo 1 (Y + 1) := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      simp only [mem_Ioo]
      exact ⟨hp.2.one_lt, by omega⟩
    have h1 : (∑ i ∈ Nat.primesLE Y, (1 / (i : ℝ)) ^ 2) ≤
        ∑ i ∈ Ioo 1 (Y + 1), (1 / (i : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i hi _ => by positivity)
    have h2 : (∑ i ∈ Ioo 1 (Y + 1), ((i : ℝ) ^ 2)⁻¹) ≤ 2 / ((1 : ℕ) + 1 : ℝ) :=
      sum_Ioo_inv_sq_le 1 (Y + 1)
    have h2' : (2 / ((1 : ℕ) + 1 : ℝ)) = 1 := by norm_num
    rw [h2'] at h2
    refine h1.trans ?_
    have heq : (∑ i ∈ Ioo 1 (Y + 1), (1 / (i : ℝ)) ^ 2) =
        ∑ i ∈ Ioo 1 (Y + 1), ((i : ℝ) ^ 2)⁻¹ := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp
    rwa [heq]
  have hprod := Real.prod_one_add_le_exp_sum (Nat.primesLE Y) (f := fun p : ℕ => (1 / (p : ℝ)) ^ 2)
    (fun p => by positivity)
  have hexp : Real.exp (∑ p ∈ Nat.primesLE Y, (1 / (p : ℝ)) ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr hsum
  have h3 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
  exact hprod.trans (hexp.trans h3)

/-- Multiples of `d` in an arbitrary interval `[a, b]`, `a ≥ 1`, at most length/d + 1. -/
private lemma card_dvd_Icc_range_le (a b d : ℕ) (ha : 1 ≤ a) (hd : 1 ≤ d) :
    (((Icc a b).filter (fun n => d ∣ n)).card : ℝ) ≤
      ((b + 1 - a : ℕ) : ℝ) / (d : ℝ) + 1 := by
  rcases le_or_gt a b with hab | hlt
  · have hI : Icc a b = Icc a (a + (b - a)) := by
      congr 1; omega
    have hL : b + 1 - a = (b - a) + 1 := by omega
    have h := card_dvd_Icc_le a (b - a) d ha hd
    rw [hI, hL]
    have he : ((b - a + 1 : ℕ) : ℝ) = ((b - a : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [he]
    exact h
  · have hempty : Icc a b = ∅ := by
      rw [Finset.Icc_eq_empty_iff]
      omega
    rw [hempty]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The large prime factors of `singProd n` contribute at most `exp 2` when the cutoff `Y`
satisfies `log M ≤ 2 Y log Y` and `n ≤ M`. -/
private lemma singProd_le_exp_small (M Y n : ℕ) (hM : 1 ≤ M) (hY : 2 ≤ Y)
    (hYlog : Real.log (M : ℝ) ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ))
    (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    LeanLab.SchnirelmannGoldbach.singProd n ≤
      Real.exp 2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)) := by
  classical
  set S := n.primeFactors.filter (fun p => ¬ p ≤ Y) with hS
  have hfirst : 1 < Y := by omega
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast hfirst)
  have hsplit : LeanLab.SchnirelmannGoldbach.singProd n =
      (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ))) *
      (∏ p ∈ S, (1 + 1 / (p : ℝ))) := by
    unfold LeanLab.SchnirelmannGoldbach.singProd
    rw [hS]
    exact (Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ Y)
      (fun p => 1 + 1 / (p : ℝ))).symm
  have hsum_le : ∑ p ∈ S, (1 / (p : ℝ)) ≤ 2 := by
    have hterm : ∀ p ∈ S, (1 / (p : ℝ)) ≤ 1 / (Y : ℝ) := by
      intro p hp
      simp only [hS, mem_filter] at hp
      have hpgt : Y < p := by omega
      have hpY : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      exact one_div_le_one_div_of_le hYpos (by exact_mod_cast hpgt.le)
    have hsum1 : ∑ p ∈ S, (1 / (p : ℝ)) ≤ ∑ p ∈ S, (1 / (Y : ℝ)) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard : (S.card : ℝ) ≤ 2 * (Y : ℝ) := by
      have hk : (S.card : ℝ) * Real.log (Y : ℝ) ≤ Real.log (M : ℝ) := by
        have h1 : ((Y : ℝ) ^ S.card) ≤ ∏ p ∈ S, (p : ℝ) := by
          have hpowNat := Finset.pow_card_le_prod S (fun p : ℕ => p) Y
            (fun p hp => by
              simp only [hS, mem_filter] at hp
              omega)
          have hcast : ((Y ^ S.card : ℕ) : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by exact_mod_cast hpowNat
          simpa using hcast
        have h2 : (∏ p ∈ S, (p : ℝ)) ≤ (n : ℝ) := by
          have hsub : S ⊆ n.primeFactors := by
            intro p hp; simp only [hS, mem_filter] at hp; exact hp.1
          have hdvd : (∏ p ∈ S, p) ∣ n := by
            have hd1 := Finset.prod_dvd_prod_of_subset S n.primeFactors (fun p : ℕ => p) hsub
            exact hd1.trans (Nat.prod_primeFactors_dvd n)
          have hle := Nat.le_of_dvd (by omega : 0 < n) hdvd
          have hcast : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
          simpa using hcast
        have h3 : ((Y : ℝ) ^ S.card) ≤ (n : ℝ) := h1.trans h2
        have h4 : ((Y : ℝ) ^ S.card) ≤ (M : ℝ) := h3.trans (by exact_mod_cast hnM)
        have h5 := Real.log_le_log (by positivity) h4
        rw [Real.log_pow] at h5
        simpa [mul_comm] using h5
      have hle := hk.trans hYlog
      exact le_of_mul_le_mul_right hle hlogY
    have hmul : (S.card : ℝ) * (1 / (Y : ℝ)) ≤ (2 * (Y : ℝ)) * (1 / (Y : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have hR : (2 * (Y : ℝ)) * (1 / (Y : ℝ)) = 2 := by
      field_simp
    linarith
  have hLarge : ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ Real.exp 2 := by
    have hp := Real.prod_one_add_le_exp_sum S (f := fun p : ℕ => 1 / (p : ℝ))
      (fun p => by positivity)
    exact hp.trans (Real.exp_le_exp.mpr hsum_le)
  rw [hsplit]
  have hsmall0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
    have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    linarith
  calc (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ))) *
        ∏ p ∈ S, (1 + 1 / (p : ℝ))
      ≤ (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ))) * Real.exp 2 :=
        mul_le_mul_of_nonneg_left hLarge hsmall0
    _ = Real.exp 2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)) := by ring

/-- Average bound for the cutoff part of `singProd` over an interval. -/
private lemma sum_smallProd_le (M Y a b : ℕ) (hY : 2 ≤ Y) (ha : 1 ≤ a) (hb : b ≤ M) :
    ∑ n ∈ Icc a b, (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)))
      ≤ 4 * ((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1 := by
  classical
  set P : Finset (Finset ℕ) := (Nat.primesLE Y).powerset with hP
  have hpow1 : ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) ≤ ((Y : ℝ) + 1) / 2 := by
    have hprod := prod_one_add_inv_primesLE_le Y hY
    have heq : (∑ t ∈ P, ∏ p ∈ t, (1 / (p : ℝ))) =
        ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) := by
      apply Finset.sum_congr rfl
      intro t ht
      simp only [one_div]
      rw [Finset.prod_inv_distrib, Nat.cast_prod]
    rw [← heq]
    rw [show P = (Nat.primesLE Y).powerset from hP]
    rw [← Finset.prod_one_add (s := Nat.primesLE Y) (f := fun p : ℕ => 1 / (p : ℝ))]
    exact hprod
  have hpow2 : ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) ^ 2 ≤ 3 := by
    have hprod := prod_one_add_inv_sq_primesLE_le Y
    have heq : (∑ t ∈ P, ∏ p ∈ t, (1 / (p : ℝ)) ^ 2) =
        ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      have hinv : (∏ p ∈ t, (1 / (p : ℝ))) = 1 / ((∏ p ∈ t, p : ℕ) : ℝ) := by
        simp only [one_div]
        rw [Finset.prod_inv_distrib, Nat.cast_prod]
      calc ∏ p ∈ t, (1 / (p : ℝ)) ^ 2
          = (∏ p ∈ t, (1 / (p : ℝ))) ^ 2 := by rw [Finset.prod_pow]
        _ = (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) ^ 2 := by rw [hinv]
    rw [← heq]
    rw [show P = (Nat.primesLE Y).powerset from hP]
    rw [← Finset.prod_one_add (s := Nat.primesLE Y) (f := fun p : ℕ => (1 / (p : ℝ)) ^ 2)]
    exact hprod
  have hpt : ∀ n ∈ Icc a b,
      (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)))
        ≤ ∑ t ∈ P, if (∏ p ∈ t, p) ∣ n then (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0 := by
    intro n hn
    set Sn := n.primeFactors.filter (fun p => p ≤ Y) with hSn
    have hsub : Sn.powerset ⊆ P := by
      intro t ht
      rw [hP, mem_powerset]
      have ht' : t ⊆ Sn := mem_powerset.mp ht
      intro p hp
      have hpSn := ht' hp
      simp only [hSn, mem_filter] at hpSn
      exact Nat.mem_primesLE.mpr ⟨hpSn.2, Nat.prime_of_mem_primeFactors hpSn.1⟩
    have hdvd : ∀ t ∈ Sn.powerset, (∏ p ∈ t, p) ∣ n := by
      intro t ht
      have ht' : t ⊆ n.primeFactors := by
        intro p hp
        have := mem_powerset.mp ht hp
        simp only [hSn, mem_filter] at this
        exact this.1
      exact (Finset.prod_dvd_prod_of_subset t n.primeFactors (fun p : ℕ => p) ht').trans
        (Nat.prod_primeFactors_dvd n)
    have heqL : (∏ p ∈ Sn, (1 + 1 / (p : ℝ))) =
        ∑ t ∈ Sn.powerset, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) := by
      rw [Finset.prod_one_add]
      apply Finset.sum_congr rfl
      intro t ht
      simp only [one_div]
      rw [Finset.prod_inv_distrib, Nat.cast_prod]
    rw [heqL]
    let T : Finset (Finset ℕ) := P.filter (fun t => (∏ p ∈ t, p) ∣ n)
    have hTsub : Sn.powerset ⊆ T := by
      intro t ht
      simp only [T, mem_filter]
      exact ⟨hsub ht, hdvd t ht⟩
    have hT : (∑ t ∈ P, if (∏ p ∈ t, p) ∣ n then
          (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0) =
        ∑ t ∈ T, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) := by
      change (∑ t ∈ P, if (∏ p ∈ t, p) ∣ n then
          (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0) =
        ∑ t ∈ P.filter (fun t => (∏ p ∈ t, p) ∣ n), (1 / ((∏ p ∈ t, p : ℕ) : ℝ))
      rw [Finset.sum_filter]
    rw [hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg hTsub
      (f := fun t => (1 / ((∏ p ∈ t, p : ℕ) : ℝ))) (fun t ht hnot => by positivity)
  have hmain : ∀ t ∈ P,
      (∑ n ∈ Icc a b, (if (∏ p ∈ t, p) ∣ n then
        (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0)) ≤
      (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) *
        (((b + 1 - a : ℕ) : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) + 1) := by
    intro t ht
    have hdpos : 0 < (∏ p ∈ t, p : ℕ) := by
      apply Finset.prod_pos
      intro p hp
      exact ((Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)).pos)
    have hd1 : 1 ≤ (∏ p ∈ t, p : ℕ) := hdpos
    have hinner : (∑ n ∈ Icc a b, (if (∏ p ∈ t, p) ∣ n then
          (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0)) =
        (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) *
          (((Icc a b).filter (fun n => (∏ p ∈ t, p) ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hinner]
    have hcard := card_dvd_Icc_range_le a b (∏ p ∈ t, p) ha hd1
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  calc ∑ n ∈ Icc a b, (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ)))
      ≤ ∑ n ∈ Icc a b, ∑ t ∈ P,
          (if (∏ p ∈ t, p) ∣ n then (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0) :=
        Finset.sum_le_sum hpt
    _ = ∑ t ∈ P, ∑ n ∈ Icc a b,
          (if (∏ p ∈ t, p) ∣ n then (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) else 0) := Finset.sum_comm
    _ ≤ ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) *
          (((b + 1 - a : ℕ) : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) + 1) :=
        Finset.sum_le_sum hmain
    _ = ((b + 1 - a : ℕ) : ℝ) * (∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) ^ 2) +
          ∑ t ∈ P, (1 / ((∏ p ∈ t, p : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t ht
        ring
    _ ≤ ((b + 1 - a : ℕ) : ℝ) * 3 + ((Y : ℝ) + 1) / 2 := by
        have hL0 : (0 : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 := mul_le_mul_of_nonneg_left hpow2 hL0
        linarith
    _ ≤ 4 * ((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1 := by
        have hL0 : (0 : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith

/-- Local first moment of `singProd` with an absolute constant. -/
private theorem local_singProd_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M Y a b : ℕ, 1 ≤ M → 2 ≤ Y →
      Real.log (M : ℝ) ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ) →
      1 ≤ a → b ≤ M →
      ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n ≤
        C * (((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1) := by
  refine ⟨4 * Real.exp 2, by positivity, fun M Y a b hM hY hYlog ha hb => ?_⟩
  have hsum : ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n ≤
      Real.exp 2 * (4 * ((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1) := by
    calc ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n
        ≤ ∑ n ∈ Icc a b, Real.exp 2 *
            (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ))) := by
          apply Finset.sum_le_sum
          intro n hn
          rcases le_or_gt a b with hab | hlt
          · have hna : 1 ≤ n := le_trans ha (mem_Icc.mp hn).1
            have hnb : n ≤ M := (mem_Icc.mp hn).2.trans hb
            exact singProd_le_exp_small M Y n hM hY hYlog hna hnb
          · have : n ∈ Icc a b := hn
            simp only [mem_Icc] at this
            omega
      _ = Real.exp 2 *
            ∑ n ∈ Icc a b, (∏ p ∈ n.primeFactors.filter (fun p => p ≤ Y), (1 + 1 / (p : ℝ))) := by
          rw [Finset.mul_sum]
      _ ≤ Real.exp 2 * (4 * ((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (sum_smallProd_le M Y a b hY ha hb) (by positivity)
  have hL0 : (0 : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hY0 : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
  have hcomp : Real.exp 2 * (4 * ((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1) ≤
      4 * Real.exp 2 * (((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1) := by
    have he : 0 < Real.exp 2 := Real.exp_pos 2
    nlinarith
  exact hsum.trans hcomp

/-- The cutoff ceiling is at least two. -/
private lemma cutoff_two_le (N : ℕ)
    (hL : 16 ≤ Real.log (2 * (N : ℝ)))
    (hl : 2 ≤ Real.log (Real.log (2 * (N : ℝ)))) :
    2 ≤ ⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊ := by
  set L := Real.log (2 * (N : ℝ)) with hLdef
  set l := Real.log L with hldef
  have hLpos : 0 < L := by linarith
  have hlpos : 0 < l := by linarith
  have hratio : 1 < L / l := by
    rw [one_lt_div hlpos]
    have := Real.log_le_sub_one_of_pos hLpos
    linarith
  have hceil := Nat.le_ceil (L / l)
  have hceil' : (1 : ℝ) < (⌈L / l⌉₊ : ℝ) := lt_of_lt_of_le hratio hceil
  have hceil'' : (1 : ℕ) < ⌈L / l⌉₊ := by exact_mod_cast hceil'
  omega

/-- The cutoff ceiling satisfies `log M ≤ 2 Y log Y`. -/
private lemma cutoff_log_bound (N : ℕ)
    (hL : 16 ≤ Real.log (2 * (N : ℝ)))
    (hl : 2 ≤ Real.log (Real.log (2 * (N : ℝ)))) :
    Real.log (2 * (N : ℝ)) ≤
      2 * (⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊ : ℝ) *
        Real.log (⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊ : ℝ) := by
  set L := Real.log (2 * (N : ℝ)) with hLdef
  set l := Real.log L with hldef
  have hLpos : 0 < L := by linarith
  have hlpos : 0 < l := by linarith
  have hqpos : 0 < L / l := by positivity
  set Y : ℕ := ⌈L / l⌉₊ with hYdef
  have hYge : L / l ≤ (Y : ℝ) := Nat.le_ceil _
  have hYpos : 0 < (Y : ℝ) := lt_of_lt_of_le hqpos hYge
  have hlogY : Real.log (L / l) ≤ Real.log (Y : ℝ) := Real.log_le_log hqpos hYge
  have hlog_div : Real.log (L / l) = l - Real.log l := by
    rw [Real.log_div hLpos.ne' hlpos.ne']
  have hlogl_le : Real.log l ≤ l / 2 := by
    have hpos2 : 0 < l / 2 := by linarith
    have h1 := Real.log_le_sub_one_of_pos hpos2
    have hsplit : Real.log l = Real.log 2 + Real.log (l / 2) := by
      have hl2 : l = 2 * (l / 2) := by ring
      conv_lhs => rw [hl2]
      rw [Real.log_mul (by norm_num) (ne_of_gt hpos2)]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogY2 : l / 2 ≤ Real.log (Y : ℝ) := by linarith
  have hYl : L ≤ (Y : ℝ) * l := by
    have := mul_le_mul_of_nonneg_right hYge hlpos.le
    have heq : (L / l) * l = L := by field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlogY2 (by positivity : (0 : ℝ) ≤ 2 * (Y : ℝ))
  have heq2 : 2 * (Y : ℝ) * (l / 2) = (Y : ℝ) * l := by ring
  linarith

/-- The cutoff ceiling divided by `K` tends to zero when `K > log N / 4`. -/
private lemma cutoff_div_K_tendsto_zero (K : ℕ → ℕ)
    (hKlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / 4 < K N) :
    Tendsto (fun N : ℕ =>
      (⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊ : ℝ) / (K N : ℝ))
      atTop (nhds 0) := by
  let L1 : ℕ → ℝ := fun N => Real.log (N : ℝ)
  let L2 : ℕ → ℝ := fun N => Real.log (2 * (N : ℝ))
  let l2 : ℕ → ℝ := fun N => Real.log (L2 N)
  let Y : ℕ → ℝ := fun N => (⌈L2 N / Real.log (L2 N)⌉₊ : ℝ)
  have hL1_top : Tendsto L1 atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2N_top : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => by
      have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      show (N : ℝ) ≤ 2 * (N : ℝ)
      nlinarith) tendsto_natCast_atTop_atTop
  have hL2_top : Tendsto L2 atTop atTop := Real.tendsto_log_atTop.comp h2N_top
  have hl2_top : Tendsto l2 atTop atTop := Real.tendsto_log_atTop.comp hL2_top
  have hbound : Tendsto (fun N : ℕ => 8 / l2 N + 4 / L1 N) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 8 / l2 N) atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp hl2_top).const_mul (8 : ℝ)
      simpa [div_eq_mul_inv] using this
    have h2 : Tendsto (fun N : ℕ => 4 / L1 N) atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp hL1_top).const_mul (4 : ℝ)
      simpa [div_eq_mul_inv] using this
    simpa using h1.add h2
  have hev : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ L1 N / 4 < K N ∧ 1 ≤ L1 N ∧ 2 ≤ l2 N :=
    (eventually_ge_atTop 3).and (hKlog.and (hL1_top.eventually_ge_atTop 1 |>.and
      (hl2_top.eventually_ge_atTop 2)))
  apply squeeze_zero'
  · filter_upwards [hev] with N hN
    obtain ⟨hN3, hK, hL1, hl2⟩ := hN
    have hKpos : (0 : ℝ) < (K N : ℝ) := by linarith
    exact div_nonneg (by positivity) hKpos.le
  · filter_upwards [hev] with N hN
    obtain ⟨hN3, hK, hL1, hl2⟩ := hN
    have hL1pos : 0 < L1 N := by linarith
    have hL2pos : 0 < L2 N := by
      dsimp [L2]
      have : (1 : ℝ) < 2 * (N : ℝ) := by
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        linarith
      exact Real.log_pos this
    have hl2pos : 0 < l2 N := by linarith
    have hKpos : (0 : ℝ) < (K N : ℝ) := by linarith
    have hL2_le : L2 N ≤ 2 * L1 N := by
      dsimp [L2, L1]
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      rw [Real.log_mul (by norm_num) hNpos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hYle : Y N ≤ L2 N / l2 N + 1 := by
      dsimp [Y, l2]
      exact (Nat.ceil_lt_add_one (div_nonneg hL2pos.le hl2pos.le)).le
    have hdiv1 : Y N / (K N : ℝ) ≤ (L2 N / l2 N + 1) / (K N : ℝ) :=
      div_le_div_of_nonneg_right hYle hKpos.le
    have hKge : L1 N / 4 ≤ (K N : ℝ) := by linarith
    have hstep : (L2 N / l2 N + 1) / (K N : ℝ) ≤ 8 / l2 N + 4 / L1 N := by
      rw [div_le_iff₀ hKpos]
      have hposgain : 0 ≤ 8 / l2 N + 4 / L1 N := by positivity
      have hm := mul_le_mul_of_nonneg_left hKge hposgain
      have he : (8 / l2 N + 4 / L1 N) * (L1 N / 4) = 2 * L1 N / l2 N + 1 := by
        field_simp
        ring
      have hL2t : L2 N / l2 N ≤ 2 * L1 N / l2 N :=
        div_le_div_of_nonneg_right hL2_le hl2pos.le
      linarith
    exact hdiv1.trans hstep
  · simpa [Y, L2] using hbound

/-- The forward interval sum and the trapezoid weighted sum differ by at most the two edge
intervals. -/
private lemma forward_trapezoid_bound (K h N : ℕ) (hK : 1 ≤ K) (hh1 : 1 ≤ h) (hhK : h ≤ K) :
    |(∑ n ∈ Icc N (N + K), Rg n) -
      (1 / (h : ℝ)) * (∑ s ∈ range (K + h),
        ((min K (s + 1) - (s + 1 - h) : ℕ) : ℝ) * Rg (N + s + 2))|
      ≤ (∑ n ∈ Icc N (N + h), Rg n) +
        (∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n) := by
  let F : ℕ → ℝ := fun j => Rg (N + j)
  let A : ℕ → ℝ := fun s => ((min K (s + 1) - (s + 1 - h) : ℕ) : ℝ)
  have hFnonneg : ∀ j, 0 ≤ F j := fun j => Rg_nonneg _
  have hAnonneg : ∀ s, 0 ≤ A s := fun s => Nat.cast_nonneg _
  have hAle : ∀ s, A s ≤ (h : ℝ) := fun s => by
    have := LeanLab.GoldbachGaps.DecompJ205.trapezoid_weight_le K h s
    dsimp only [A]
    exact_mod_cast this
  -- S as a range sum
  have hS_eq : (∑ n ∈ Icc N (N + K), Rg n) = ∑ j ∈ range (K + 1), F j := by
    have hI : Icc N (N + K) = Ico N (N + K + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, show N + K + 1 - N = K + 1 by omega]
  -- W reindexed
  have hW_eq : (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) =
      ∑ j ∈ Ico 2 (K + h + 2), A (j - 2) * F j := by
    apply Finset.sum_bij (fun s _ => s + 2)
    case hi =>
      intro s hs
      simp only [mem_range] at hs
      simp only [mem_Ico]
      omega
    case h =>
      intro s hs
      simp only [mem_range] at hs
      have hs2 : s + 2 - 2 = s := by omega
      dsimp only [F, A]
      rw [hs2]
      congr 1
    case i_inj =>
      intro s1 _ s2 _ heq
      omega
    case i_surj =>
      intro j hj
      simp only [mem_Ico] at hj
      refine ⟨j - 2, ?_, ?_⟩
      · simp only [mem_range]
        omega
      · omega
  -- split W into ramp, plateau, tail
  set g : ℕ → ℝ := fun j => A (j - 2) * F j with hg
  have hsplit1 : (∑ j ∈ Ico 2 (K + h + 2), g j) =
      (∑ j ∈ Ico 2 (h + 1), g j) + ∑ j ∈ Ico (h + 1) (K + h + 2), g j := by
    exact (Finset.sum_Ico_consecutive g (by omega) (by omega)).symm
  have hsplit2 : (∑ j ∈ Ico (h + 1) (K + h + 2), g j) =
      (∑ j ∈ Ico (h + 1) (K + 1), g j) + ∑ j ∈ Ico (K + 1) (K + h + 2), g j := by
    exact (Finset.sum_Ico_consecutive g (by omega) (by omega)).symm
  have hplat : ∀ j ∈ Ico (h + 1) (K + 1), g j = (h : ℝ) * F j := by
    intro j hj
    simp only [mem_Ico] at hj
    have hw : min K (j - 2 + 1) - (j - 2 + 1 - h) = h := by
      have := LeanLab.GoldbachGaps.DecompJ205.trapezoid_weight_plateau K h (j - 2)
        (by omega) (by omega)
      simpa using this
    simp only [g, A, hw]
  have hP_eq : (∑ j ∈ Ico (h + 1) (K + 1), g j) =
      (h : ℝ) * ∑ j ∈ Ico (h + 1) (K + 1), F j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hplat
  -- split S
  have hSsplit : (∑ j ∈ range (K + 1), F j) =
      (∑ j ∈ Ico 0 (h + 1), F j) + ∑ j ∈ Ico (h + 1) (K + 1), F j := by
    rw [show range (K + 1) = Ico 0 (K + 1) by ext x; simp]
    exact (Finset.sum_Ico_consecutive F (by omega : 0 ≤ h + 1) (by omega : h + 1 ≤ K + 1)).symm
  -- edge sums as range expressions
  have hE1 : (∑ n ∈ Icc N (N + h), Rg n) = ∑ j ∈ Ico 0 (h + 1), F j := by
    have hI : Icc N (N + h) = Ico N (N + h + 1) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, show N + h + 1 - N = h + 1 by omega]
    rw [show range (h + 1) = Ico 0 (h + 1) by ext x; simp]
  have hE2 : (∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n) =
      ∑ j ∈ Ico (K + 1) (K + h + 2), F j := by
    have hI : Icc (N + K + 1) (N + K + h + 1) = Ico (N + K + 1) (N + K + h + 2) := by
      ext x; simp only [mem_Icc, mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, show N + K + h + 2 - (N + K + 1) = h + 1 by omega]
    rw [Finset.sum_Ico_eq_sum_range, show K + h + 2 - (K + 1) = h + 1 by omega]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [F]
    congr 1
    omega
  have hW_decomp : (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) =
      (∑ j ∈ Ico 2 (h + 1), g j) + (h : ℝ) * (∑ j ∈ Ico (h + 1) (K + 1), F j) +
        ∑ j ∈ Ico (K + 1) (K + h + 2), g j := by
    rw [hW_eq, hsplit1, hsplit2, hP_eq]
    ring
  -- the two inequalities
  have hHead_nonneg : 0 ≤ ∑ j ∈ Ico 0 (h + 1), F j :=
    Finset.sum_nonneg (fun j _ => hFnonneg j)
  have hRamp_le : (∑ j ∈ Ico 2 (h + 1), g j) ≤
      (h : ℝ) * (∑ j ∈ Ico 0 (h + 1), F j) := by
    have hsub : Ico 2 (h + 1) ⊆ Ico 0 (h + 1) := by
      intro x hx; simp only [mem_Ico] at hx ⊢; omega
    have h1 : (∑ j ∈ Ico 2 (h + 1), g j) ≤
        ∑ j ∈ Ico 2 (h + 1), (h : ℝ) * F j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hAle (j - 2)) (hFnonneg j)
    have h2 : (∑ j ∈ Ico 2 (h + 1), (h : ℝ) * F j) ≤
        (h : ℝ) * ∑ j ∈ Ico 0 (h + 1), F j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro j hj hnot
      exact mul_nonneg (Nat.cast_nonneg h) (hFnonneg j)
    exact h1.trans h2
  have hTail_le : (∑ j ∈ Ico (K + 1) (K + h + 2), g j) ≤
      (h : ℝ) * (∑ j ∈ Ico (K + 1) (K + h + 2), F j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (hAle (j - 2)) (hFnonneg j)
  have hTail_nonneg : 0 ≤ ∑ j ∈ Ico (K + 1) (K + h + 2), g j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hAnonneg (j - 2)) (hFnonneg j))
  have hRamp_nonneg : 0 ≤ ∑ j ∈ Ico 2 (h + 1), g j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hAnonneg (j - 2)) (hFnonneg j))
  have hineq1 : (h : ℝ) * (∑ n ∈ Icc N (N + K), Rg n) -
      (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) ≤
      (h : ℝ) * (∑ n ∈ Icc N (N + h), Rg n) := by
    rw [hS_eq, hSsplit, hW_decomp, hE1]
    have e : (h : ℝ) * ((∑ j ∈ Ico 0 (h + 1), F j) + ∑ j ∈ Ico (h + 1) (K + 1), F j) -
        ((∑ j ∈ Ico 2 (h + 1), g j) + (h : ℝ) * ∑ j ∈ Ico (h + 1) (K + 1), F j +
          ∑ j ∈ Ico (K + 1) (K + h + 2), g j)
        = (h : ℝ) * (∑ j ∈ Ico 0 (h + 1), F j) -
          (∑ j ∈ Ico 2 (h + 1), g j) - (∑ j ∈ Ico (K + 1) (K + h + 2), g j) := by ring
    rw [e]
    linarith [hRamp_nonneg, hTail_nonneg]
  have hineq2 : (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) -
      (h : ℝ) * (∑ n ∈ Icc N (N + K), Rg n) ≤
      (h : ℝ) * (∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n) := by
    rw [hS_eq, hSsplit, hW_decomp, hE2]
    have e : ((∑ j ∈ Ico 2 (h + 1), g j) + (h : ℝ) * ∑ j ∈ Ico (h + 1) (K + 1), F j +
          ∑ j ∈ Ico (K + 1) (K + h + 2), g j) -
        (h : ℝ) * ((∑ j ∈ Ico 0 (h + 1), F j) + ∑ j ∈ Ico (h + 1) (K + 1), F j)
        = (∑ j ∈ Ico (K + 1) (K + h + 2), g j) -
          ((h : ℝ) * (∑ j ∈ Ico 0 (h + 1), F j) - (∑ j ∈ Ico 2 (h + 1), g j)) := by ring
    rw [e]
    linarith [hRamp_le, hTail_le]
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
  have h1' : (∑ n ∈ Icc N (N + K), Rg n) -
      (1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) ≤
      ∑ n ∈ Icc N (N + h), Rg n := by
    have hprod : (h : ℝ) * ((∑ n ∈ Icc N (N + K), Rg n) -
        (1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2))) ≤
        (h : ℝ) * (∑ n ∈ Icc N (N + h), Rg n) := by
      calc (h : ℝ) * ((∑ n ∈ Icc N (N + K), Rg n) -
            (1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2)))
          = (h : ℝ) * (∑ n ∈ Icc N (N + K), Rg n) -
            (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) := by field_simp
        _ ≤ (h : ℝ) * (∑ n ∈ Icc N (N + h), Rg n) := hineq1
    exact le_of_mul_le_mul_left hprod hhpos
  have h2' : (1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) -
      (∑ n ∈ Icc N (N + K), Rg n) ≤
      ∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n := by
    have hprod : (h : ℝ) * ((1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) -
        (∑ n ∈ Icc N (N + K), Rg n)) ≤
        (h : ℝ) * (∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n) := by
      calc (h : ℝ) * ((1 / (h : ℝ)) * (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) -
            (∑ n ∈ Icc N (N + K), Rg n))
          = (∑ s ∈ range (K + h), A s * Rg (N + s + 2)) -
            (h : ℝ) * (∑ n ∈ Icc N (N + K), Rg n) := by field_simp
        _ ≤ (h : ℝ) * (∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n) := hineq2
    exact le_of_mul_le_mul_left hprod hhpos
  have hsum1_nonneg : 0 ≤ ∑ n ∈ Icc N (N + h), Rg n :=
    Finset.sum_nonneg (fun n _ => Rg_nonneg n)
  have hsum2_nonneg : 0 ≤ ∑ n ∈ Icc (N + K + 1) (N + K + h + 1), Rg n :=
    Finset.sum_nonneg (fun n _ => Rg_nonneg n)
  rw [abs_le]
  constructor <;> linarith

/-- Bound on a forward interval of `Rg` from the local singular product bound. -/
private lemma Rg_interval_le_local (C_Rg C_loc : ℝ)
    (hC_Rg0 : 0 ≤ C_Rg)
    (hC_Rg : ∀ n : ℕ, 3 ≤ n → Rg n ≤
      C_Rg * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n)
    (hC_loc : ∀ M Y a b : ℕ, 1 ≤ M → 2 ≤ Y →
      Real.log (M : ℝ) ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ) →
      1 ≤ a → b ≤ M →
      ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n ≤
        C_loc * (((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1))
    (N Y a b : ℕ) (hN : 3 ≤ N) (hY : 2 ≤ Y)
    (hYlog : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * (Y : ℝ) * Real.log (Y : ℝ))
    (ha : 3 ≤ a) (hb : b ≤ 2 * N) :
    ∑ n ∈ Icc a b, Rg n ≤
      2 * C_Rg * (N : ℝ) *
        (C_loc * (((b + 1 - a : ℕ) : ℝ) + (Y : ℝ) + 1)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpt : ∀ n ∈ Icc a b, Rg n ≤ (2 * C_Rg * (N : ℝ)) *
      LeanLab.SchnirelmannGoldbach.singProd n := by
    intro n hn
    obtain ⟨hna, hnb⟩ := mem_Icc.mp hn
    have hn3 : 3 ≤ n := le_trans ha hna
    have hle := hC_Rg n hn3
    have hn2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have : n ≤ 2 * N := hnb.trans hb
      exact_mod_cast this
    have hsp : 0 ≤ LeanLab.SchnirelmannGoldbach.singProd n :=
      LeanLab.SchnirelmannGoldbach.singProd_nonneg n
    have h1 : C_Rg * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n ≤
        C_Rg * (2 * (N : ℝ)) * LeanLab.SchnirelmannGoldbach.singProd n := by
      apply mul_le_mul_of_nonneg_right _ hsp
      exact mul_le_mul_of_nonneg_left hn2N hC_Rg0
    have h2 : C_Rg * (2 * (N : ℝ)) * LeanLab.SchnirelmannGoldbach.singProd n =
        2 * C_Rg * (N : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by ring
    linarith
  have hsum1 := Finset.sum_le_sum hpt
  have hsum1' : (∑ n ∈ Icc a b, Rg n) ≤
      (2 * C_Rg * (N : ℝ)) * ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n := by
    calc ∑ n ∈ Icc a b, Rg n
        ≤ ∑ n ∈ Icc a b, (2 * C_Rg * (N : ℝ)) *
            LeanLab.SchnirelmannGoldbach.singProd n := hsum1
      _ = (2 * C_Rg * (N : ℝ)) *
            ∑ n ∈ Icc a b, LeanLab.SchnirelmannGoldbach.singProd n := by
          rw [Finset.mul_sum]
  have hsum2 := hC_loc (2 * N) Y a b (by omega) hY hYlog (by omega) hb
  have hmul := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 2 * C_Rg * (N : ℝ))
  exact hsum1'.trans hmul

/-- LEAF: Goldston page 292, display 7 and the differencing after it: under the Theorem's range
`1 ≤ K ≤ N / log³ N` and `J(N, K) = o(K² N)`, the weighted Goldbach count over the printed
interval satisfies `Σ_{N ≤ n ≤ N + K} R(n) ~ K N`. HARD: the Fejér sum of display 6 is centred
at `N` with half width `K`, the printed interval is centred at `N + K/2` with half width `K/2`;
U-1613 suggests the trapezoid route with Cauchy's inequality and the pair sieve bound
`J(N, h) ≪ h² N`, see `DecompJ205.leaf_relabel`. -/
theorem leaf_sum_Rg_interval_asymp (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * N)) atTop (nhds 1) := by
  have hKlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / 4 < K N :=
    LeanLab.GoldbachGaps.DecompJ205.width_eventually_gt_log K (hK.mono fun _ h => h.1) hJ
  have hKtop : Tendsto K atTop atTop :=
    LeanLab.GoldbachGaps.DecompJ205.width_tendsto_atTop K (hK.mono fun _ h => h.1) hJ
  obtain ⟨C_Rg, hC_Rgpos, hC_Rg⟩ := Rg_le_singProd_mul
  obtain ⟨C_loc, hC_locpos, hC_loc⟩ := local_singProd_bound
  let Y : ℕ → ℕ := fun N =>
    ⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊
  have hYdiv : Tendsto (fun N : ℕ => (Y N : ℝ) / (K N : ℝ)) atTop (nhds 0) :=
    cutoff_div_K_tendsto_zero K hKlog
  have hLog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2N_top : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun N : ℕ => by
      have h0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      show (N : ℝ) ≤ 2 * (N : ℝ)
      nlinarith) tendsto_natCast_atTop_atTop
  have hLog2_top : Tendsto (fun N : ℕ => Real.log (2 * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp h2N_top
  have hl2_top : Tendsto (fun N : ℕ => Real.log (Real.log (2 * (N : ℝ)))) atTop atTop :=
    Real.tendsto_log_atTop.comp hLog2_top
  have hYev : ∀ᶠ N : ℕ in atTop,
      2 ≤ Y N ∧ Real.log ((2 * N : ℕ) : ℝ) ≤
        2 * (Y N : ℝ) * Real.log (Y N : ℝ) := by
    filter_upwards [hLog2_top.eventually_ge_atTop 16, hl2_top.eventually_ge_atTop 2] with N hL hl
    have hYeq : Y N =
        ⌈Real.log (2 * (N : ℝ)) / Real.log (Real.log (2 * (N : ℝ)))⌉₊ := rfl
    have hcast : Real.log ((2 * N : ℕ) : ℝ) = Real.log (2 * (N : ℝ)) := by
      congr 1
      push_cast
      ring
    rw [hcast, hYeq]
    exact ⟨cutoff_two_le N hL hl, cutoff_log_bound N hL hl⟩
  have hCedge_pos : 0 < 4 * C_Rg * C_loc := by positivity
  set Cedge : ℝ := 4 * C_Rg * C_loc with hCedge_def
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 : ℝ) (24 * Cedge / δ))
  have hm2 : 2 ≤ m := by
    have h2 : (2 : ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
    exact_mod_cast le_of_lt h2
  have hmsmall : Cedge * (2 / (m : ℝ)) < δ / 6 := by
    have hbig : 24 * Cedge / δ < (m : ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h1 : 24 * Cedge < (m : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ] at hbig
    rw [mul_div_assoc', div_lt_iff₀ hmpos]
    nlinarith
  let hh : ℕ → ℕ := fun N => ⌈(K N : ℝ) / (m : ℝ)⌉₊
  have hh_ev : ∀ᶠ N : ℕ in atTop,
      (1 / (m : ℝ)) * (K N : ℝ) ≤ (hh N : ℝ) ∧ hh N ≤ K N := by
    filter_upwards [hK] with N hKN
    obtain ⟨hK1, hKNbound⟩ := hKN
    constructor
    · have hceil := Nat.le_ceil ((K N : ℝ) / (m : ℝ))
      have hmul : (1 / (m : ℝ)) * (K N : ℝ) = (K N : ℝ) / (m : ℝ) := by ring
      rw [hmul]
      exact hceil
    · show ⌈(K N : ℝ) / (m : ℝ)⌉₊ ≤ K N
      rw [Nat.ceil_le]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      have hK0 : (0 : ℝ) ≤ K N := Nat.cast_nonneg _
      nlinarith
  have hε : (0 : ℝ) < 1 / (m : ℝ) := by positivity
  have hWlim : Tendsto (fun N : ℕ =>
      (∑ s ∈ range (K N + hh N),
        ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
        ((K N : ℝ) * (hh N : ℝ) * (N : ℝ))) atTop (nhds 1) :=
    LeanLab.GoldbachGaps.DecompJ205.weighted_trapezoid_Rg_asymp K hh (1 / (m : ℝ))
      hε hK hh_ev hJ
  have hWclose : ∀ᶠ N : ℕ in atTop,
      |(∑ s ∈ range (K N + hh N),
        ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
        ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)) - 1| < δ / 2 := by
    have hball := hWlim.eventually (Metric.ball_mem_nhds (1 : ℝ) (by positivity : (0 : ℝ) < δ / 2))
    filter_upwards [hball] with N hN
    simpa [Real.dist_eq] using hN
  have hYsmall : ∀ᶠ N : ℕ in atTop, Cedge * ((Y N : ℝ) / (K N : ℝ)) < δ / 6 := by
    have he := hYdiv.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / (6 * Cedge) by positivity))
    filter_upwards [he] with N hN
    have hpos : 0 < Cedge := hCedge_pos
    have hmul := mul_lt_mul_of_pos_left hN hpos
    have heq : Cedge * (δ / (6 * Cedge)) = δ / 6 := by field_simp
    linarith
  obtain ⟨B, hB⟩ := exists_nat_gt (12 * Cedge / δ)
  have hKbig : ∀ᶠ N : ℕ in atTop, Cedge * (2 / (K N : ℝ)) < δ / 6 := by
    filter_upwards [hKtop.eventually_ge_atTop B] with N hKN
    have hBpos : (0 : ℝ) < (B : ℝ) := lt_trans (by positivity) hB
    have hKB : (B : ℝ) ≤ (K N : ℝ) := by exact_mod_cast hKN
    have hKpos : (0 : ℝ) < (K N : ℝ) := lt_of_lt_of_le hBpos hKB
    have h1 : 12 * Cedge < (B : ℝ) * δ := by
      rw [div_lt_iff₀ hδ] at hB
      linarith
    have h2 : 12 * Cedge < (K N : ℝ) * δ :=
      lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hKB hδ.le)
    rw [mul_div_assoc', div_lt_iff₀ hKpos]
    nlinarith
  have hedges : ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
        ((∑ s ∈ range (K N + hh N),
          ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
          ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)))| < δ / 2 := by
    filter_upwards [hK, hKlog, hYev, hh_ev, hYsmall, hKbig,
      hKtop.eventually_ge_atTop m, eventually_ge_atTop 3,
      hLog2_top.eventually_ge_atTop 16] with N hKN hKlogN hYN hhN hYsm hKsm hKm hN3 hLog2N
    obtain ⟨hK1, hKNbound⟩ := hKN
    obtain ⟨hhlo, hhKi⟩ := hhN
    obtain ⟨hY2, hYlog⟩ := hYN
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hK1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hh1 : 1 ≤ hh N := by
      have : (1 : ℝ) ≤ (hh N : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((1 / (m : ℝ)) * (K N : ℝ)) := by
          have hKm' : (m : ℝ) ≤ (K N : ℝ) := by exact_mod_cast hKm
          have : (1 / (m : ℝ)) * (m : ℝ) = 1 := by field_simp
          calc (1 : ℝ) = (1 / (m : ℝ)) * (m : ℝ) := this.symm
            _ ≤ (1 / (m : ℝ)) * (K N : ℝ) := mul_le_mul_of_nonneg_left hKm' (by positivity)
        linarith
      exact_mod_cast this
    have hhK : hh N ≤ K N := hhKi
    have hhpos : (0 : ℝ) < (hh N : ℝ) := by exact_mod_cast hh1
    have hLogN_ge : 4 ≤ Real.log (N : ℝ) := by
      have hL2 : 16 ≤ Real.log (2 * (N : ℝ)) := hLog2N
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      rw [Real.log_mul (by norm_num) hNpos.ne'] at hL2
      linarith
    have hKleN : K N ≤ N := by
      by_contra hnot
      have hKNle := K_le_N hN3 hKNbound
      exact hnot hKNle
    have hKleN4 : (K N : ℝ) ≤ (N : ℝ) / 4 := by
      have hL3 : (4 : ℝ) ≤ Real.log (N : ℝ) ^ 3 := by
        have h4 : (4 : ℝ) ≤ Real.log (N : ℝ) := hLogN_ge
        nlinarith [sq_nonneg (Real.log (N : ℝ)), pow_pos (by linarith : (0 : ℝ) < Real.log (N : ℝ)) 3]
      have hdivle : (N : ℝ) / Real.log (N : ℝ) ^ 3 ≤ (N : ℝ) / 4 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by norm_num) hL3
      exact hKNbound.trans hdivle
    have hhK4 : (hh N : ℝ) ≤ (N : ℝ) / 4 :=
      le_trans (by exact_mod_cast hhK) hKleN4
    have hb1 : N + hh N ≤ 2 * N := by
      have h : ((N + hh N : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        push_cast
        have : (hh N : ℝ) ≤ (N : ℝ) := by linarith
        linarith
      exact_mod_cast h
    have hb2 : N + K N + hh N + 1 ≤ 2 * N := by
      have h : ((N + K N + hh N + 1 : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
        push_cast
        have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
        have hK4 : (K N : ℝ) ≤ (N : ℝ) / 4 := hKleN4
        nlinarith
      exact_mod_cast h
    have hEdge1 := Rg_interval_le_local C_Rg C_loc hC_Rgpos.le hC_Rg hC_loc N (Y N)
      N (N + hh N) hN3 hY2 hYlog (by omega) hb1
    have hEdge2 := Rg_interval_le_local C_Rg C_loc hC_Rgpos.le hC_Rg hC_loc N (Y N)
      (N + K N + 1) (N + K N + hh N + 1) hN3 hY2 hYlog (by omega) hb2
    have htra := forward_trapezoid_bound (K N) (hh N) N hK1 hh1 hhK
    have hlen1 : N + hh N + 1 - N = hh N + 1 := by omega
    have hlen2 : N + K N + hh N + 1 + 1 - (N + K N + 1) = hh N + 1 := by omega
    -- combine edge sums
    have hEdgeSum : (∑ n ∈ Icc N (N + hh N), Rg n) +
        (∑ n ∈ Icc (N + K N + 1) (N + K N + hh N + 1), Rg n) ≤
        Cedge * (N : ℝ) * (((hh N : ℝ) + (Y N : ℝ) + 2)) := by
      have hsumEdge := add_le_add hEdge1 hEdge2
      rw [hlen1] at hsumEdge
      rw [hlen2] at hsumEdge
      have hcalc : 2 * C_Rg * (N : ℝ) *
            (C_loc * (((hh N + 1 : ℕ) : ℝ) + (Y N : ℝ) + 1)) +
          2 * C_Rg * (N : ℝ) *
            (C_loc * (((hh N + 1 : ℕ) : ℝ) + (Y N : ℝ) + 1)) =
          Cedge * (N : ℝ) * ((hh N : ℝ) + (Y N : ℝ) + 2) := by
        dsimp only [Cedge]
        push_cast
        ring
      linarith
    -- compare with the trapezoid sum
    have hcomp : |(∑ n ∈ Icc N (N + K N), Rg n) -
        (1 / (hh N : ℝ)) * (∑ s ∈ range (K N + hh N),
          ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2))| ≤
        Cedge * (N : ℝ) * ((hh N : ℝ) + (Y N : ℝ) + 2) :=
      htra.trans hEdgeSum
    -- divide by K N
    have hdiv_comp : |(∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
        ((∑ s ∈ range (K N + hh N),
          ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
          ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)))| ≤
        Cedge * ((hh N : ℝ) + (Y N : ℝ) + 2) / (K N : ℝ) := by
      have hden : 0 < (K N : ℝ) * (N : ℝ) := mul_pos hKpos hNpos
      have heq : (∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
          ((∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ))) =
          ((∑ n ∈ Icc N (N + K N), Rg n) -
            (1 / (hh N : ℝ)) * (∑ s ∈ range (K N + hh N),
              ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2))) /
            ((K N : ℝ) * (N : ℝ)) := by
        field_simp [hKpos.ne', hhpos.ne', hNpos.ne']
      rw [heq, abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hRhs : Cedge * ((hh N : ℝ) + (Y N : ℝ) + 2) / (K N : ℝ) *
            ((K N : ℝ) * (N : ℝ)) =
          Cedge * (N : ℝ) * ((hh N : ℝ) + (Y N : ℝ) + 2) := by
        field_simp [hKpos.ne']
      rw [hRhs]
      exact hcomp
    have hhK_bound : (hh N : ℝ) / (K N : ℝ) ≤ 2 / (m : ℝ) := by
      have hceil_lt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (K N : ℝ) / (m : ℝ) by positivity)
      have hlt : (hh N : ℝ) < (K N : ℝ) / (m : ℝ) + 1 := hceil_lt
      rw [div_le_iff₀ hKpos]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hKm' : (m : ℝ) ≤ (K N : ℝ) := by exact_mod_cast hKm
      have h1 : (1 : ℝ) ≤ (K N : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hmpos]
        linarith
      have he : (2 / (m : ℝ)) * (K N : ℝ) =
          (K N : ℝ) / (m : ℝ) + (K N : ℝ) / (m : ℝ) := by
        field_simp [hmpos.ne']
        ring
      rw [he]
      exact le_of_lt (lt_of_lt_of_le hlt (by linarith))
    have hfinal_ub : Cedge * ((hh N : ℝ) + (Y N : ℝ) + 2) / (K N : ℝ) < δ / 2 := by
      have hsplit : Cedge * ((hh N : ℝ) + (Y N : ℝ) + 2) / (K N : ℝ) =
          Cedge * ((hh N : ℝ) / (K N : ℝ)) + Cedge * ((Y N : ℝ) / (K N : ℝ)) +
            Cedge * (2 / (K N : ℝ)) := by
        field_simp [hKpos.ne']
      rw [hsplit]
      have h1 : Cedge * ((hh N : ℝ) / (K N : ℝ)) < δ / 6 := by
        have := mul_le_mul_of_nonneg_left hhK_bound hCedge_pos.le
        have h2 : Cedge * (2 / (m : ℝ)) < δ / 6 := hmsmall
        linarith
      linarith [hYsm, hKsm]
    exact hdiv_comp.trans_lt hfinal_ub
  have hevent : ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) - 1| < δ := by
    filter_upwards [hWclose, hedges] with N hW hE
    have htri : |(∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) - 1| ≤
        |(∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
          (∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ))| +
        |(∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)) - 1| := by
      have habs := abs_add_le
        ((∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
          (∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)))
        ((∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)) - 1)
      have hsum : ((∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) -
          (∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ))) +
          ((∑ s ∈ range (K N + hh N),
            ((min (K N) (s + 1) - (s + 1 - hh N) : ℕ) : ℝ) * Rg (N + s + 2)) /
            ((K N : ℝ) * (hh N : ℝ) * (N : ℝ)) - 1) =
          (∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * (N : ℝ)) - 1 := by ring
      rwa [hsum] at habs
    linarith
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hevent
  refine ⟨N0, fun N hN => ?_⟩
  exact hN0 N hN

/-- LEAF: Goldston page 292, the passage from `R` to `r` in Corollary 1: for `K` in the Theorem's
range, `Σ_{N ≤ n ≤ N + K} R(n) ~ K N` implies `Σ_{N ≤ n ≤ N + K} r(n) ~ K N / log² N`. Lower half:
`R(n) ≤ r(n) log² (N + K)` and `log (N + K) ~ log N`. Upper half: a pair with both primes above
`y = N / log³ N` has weight at least `log² y`, the other pairs number at most `2 (K + 1) π(y)`,
which is `o(K N / log² N)`, and `log y ~ log N`. MEDIUM: routine bounds, the lemmas
`Rg_le_rg`, `rsumr_ge`, `rsumr_le` of `Goldston1990Cor1` do most of it. True for every `K ≥ 1`,
no growth of `K` needed. -/
theorem leaf_rg_of_Rg_interval (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hR : Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * N)) atTop
      (nhds 1)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) / ((K N : ℝ) * N / Real.log N ^ 2))
      atTop (nhds 1) := by
  have tL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tinv : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tL
  have tll : Tendsto (fun N : ℕ => Real.log (Real.log N) / Real.log N) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tL
    simpa [Function.comp_def] using this
  have t2 : Tendsto (fun N : ℕ => Real.log N ^ 2 / (N : ℝ)) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have t4 : Tendsto (fun N : ℕ => Real.log N ^ 4 / (N : ℝ)) atTop (nhds 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 (by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  -- the lower function
  set Lk : ℕ → ℝ := fun N => Real.log ((N + K N : ℕ) : ℝ) with hLk
  set fR : ℕ → ℝ := fun N => (∑ n ∈ Icc N (N + K N), Rg n) / ((K N : ℝ) * N) with hfR
  -- L / Lk → 1, squeezed between 1 / (1 + 1/L) and 1
  have tlow : Tendsto (fun N : ℕ => (1 + (Real.log N)⁻¹)⁻¹) atTop (nhds 1) := by
    have := (tinv.const_add 1).inv₀ (by norm_num)
    simpa using this
  have eL : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log N := tL.eventually_ge_atTop 2
  have e4 : ∀ᶠ N : ℕ in atTop, Real.log N ^ 4 / (N : ℝ) < 1 := t4.eventually (Iio_mem_nhds one_pos)
  have eN : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have ev := hK.and (eL.and (e4.and eN))
  have hLLk : ∀ᶠ N : ℕ in atTop, (1 + (Real.log N)⁻¹)⁻¹ ≤ Real.log N / Lk N ∧
      Real.log N / Lk N ≤ 1 ∧ 0 < Lk N := by
    filter_upwards [ev] with N ⟨⟨hK1, hKN⟩, hL2, _, hN1⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hL0 : 0 < Real.log N := by linarith
    have hL3 : 1 ≤ Real.log N ^ 3 := one_le_pow₀ (by linarith)
    have hKleN : (K N : ℝ) ≤ N := le_trans hKN (div_le_self hNpos.le hL3)
    have hlo : Real.log N ≤ Lk N := by
      simp only [hLk]; push_cast
      exact Real.log_le_log hNpos (by have : (0:ℝ) ≤ K N := Nat.cast_nonneg _; linarith)
    have hhi : Lk N ≤ Real.log N + 1 := by
      simp only [hLk]; push_cast
      have h2N : (N : ℝ) + K N ≤ 2 * N := by linarith
      have := Real.log_le_log (by positivity) h2N
      rw [Real.log_mul (by norm_num) hNpos.ne'] at this
      have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hLk0 : 0 < Lk N := by linarith
    refine ⟨?_, (div_le_one hLk0).2 hlo, hLk0⟩
    rw [show 1 + (Real.log N)⁻¹ = (Real.log N + 1) / Real.log N by field_simp, inv_div]
    exact div_le_div_of_nonneg_left hL0.le hLk0 hhi
  have tLLk : Tendsto (fun N : ℕ => Real.log N / Lk N) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tlow tendsto_const_nhds
      (hLLk.mono fun _ h => h.1) (hLLk.mono fun _ h => h.2.1)
  -- L / log y → 1 with y = N / L⁴
  have tly : Tendsto (fun N : ℕ => (1 - 4 * (Real.log (Real.log N) / Real.log N))⁻¹) atTop
      (nhds 1) := by
    have := ((tll.const_mul 4).const_sub 1).inv₀ (by norm_num)
    simpa using this
  have tlower : Tendsto (fun N : ℕ => fR N * (Real.log N / Lk N) ^ 2) atTop (nhds 1) := by
    simpa using hR.mul (tLLk.pow 2)
  have tupper : Tendsto (fun N : ℕ => fR N * (1 - 4 * (Real.log (Real.log N) / Real.log N))⁻¹ ^ 2
      + (4 * (Real.log N)⁻¹ ^ 2 + 4 * (Real.log N ^ 2 / (N : ℝ)))) atTop (nhds 1) := by
    have := (hR.mul (tly.pow 2)).add (((tinv.pow 2).const_mul 4).add (t2.const_mul 4))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tlower tupper
  · filter_upwards [ev, hLLk] with N ⟨⟨hK1, hKN⟩, hL2, h4, hN1⟩ ⟨_, _, hLk0⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hKpos : (0 : ℝ) < K N := by exact_mod_cast hK1
    have hL0 : 0 < Real.log N := by linarith
    have hsum : (∑ n ∈ Icc N (N + K N), Rg n) ≤
        (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) * Lk N ^ 2 := by
      rw [sum_mul]
      exact sum_le_sum fun n hn => Rg_le_rg (mem_Icc.mp hn).2
    simp only [hfR]
    rw [div_pow, show (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) / ((K N : ℝ) * N / Real.log N ^ 2) =
      (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) * Real.log N ^ 2 / ((K N : ℝ) * N) by field_simp]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (∑ n ∈ Icc N (N + K N), Rg n) * Real.log N ^ 2 ≤
        (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) * Lk N ^ 2 * Real.log N ^ 2 :=
      mul_le_mul_of_nonneg_right hsum (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ (K N : ℝ) * N)]
  · filter_upwards [ev] with N ⟨⟨hK1, hKN⟩, hL2, h4, hN1⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hKpos : (0 : ℝ) < K N := by exact_mod_cast hK1
    have hK1r : (1 : ℝ) ≤ K N := by exact_mod_cast hK1
    set L := Real.log N with hL
    have hL0 : 0 < L := by linarith
    set y : ℝ := N / L ^ 4 with hy
    have hL4 : 0 < L ^ 4 := by positivity
    have hy1 : 1 < y := by
      rw [hy, lt_div_iff₀ hL4, one_mul]; rwa [div_lt_one hNpos] at h4
    have hly : Real.log y = L * (1 - 4 * (Real.log L / L)) := by
      rw [hy, Real.log_div hNpos.ne' hL4.ne', Real.log_pow]; field_simp; push_cast; ring
    have hlyp : 0 < Real.log y := Real.log_pos hy1
    have hsum : (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) ≤
        (∑ n ∈ Icc N (N + K N), Rg n) / Real.log y ^ 2 + (K N + 1) * (2 * (y + 1)) := by
      calc (∑ n ∈ Icc N (N + K N), (rg n : ℝ))
          ≤ ∑ n ∈ Icc N (N + K N), (Rg n / Real.log y ^ 2 + 2 * (y + 1)) :=
            sum_le_sum fun n _ => rg_le_Rg n hy1
        _ = _ := by
          rw [sum_add_distrib, ← sum_div, sum_const, Nat.card_Icc,
            show N + K N + 1 - N = K N + 1 by omega, nsmul_eq_mul]
          push_cast; ring
    have hfac : (1 - 4 * (Real.log L / L))⁻¹ = L / Real.log y := by
      rw [hly]; field_simp
    rw [hfac]
    simp only [hfR]
    set SR := ∑ n ∈ Icc N (N + K N), Rg n with hSR
    set Sr := ∑ n ∈ Icc N (N + K N), (rg n : ℝ) with hSr
    have hk2 : ((K N : ℝ) + 1) / K N ≤ 2 := by rw [div_le_iff₀ hKpos]; linarith
    have hyL : 0 ≤ 2 * (y + 1) * L ^ 2 / N := by positivity
    calc Sr / ((K N : ℝ) * N / L ^ 2) = Sr * L ^ 2 / ((K N : ℝ) * N) := by field_simp
      _ ≤ (SR / Real.log y ^ 2 + (K N + 1) * (2 * (y + 1))) * L ^ 2 / ((K N : ℝ) * N) := by
          gcongr
      _ = SR / ((K N : ℝ) * N) * (L / Real.log y) ^ 2 +
            ((K N : ℝ) + 1) / K N * (2 * (y + 1) * L ^ 2 / N) := by
          field_simp
      _ ≤ SR / ((K N : ℝ) * N) * (L / Real.log y) ^ 2 + 2 * (2 * (y + 1) * L ^ 2 / N) := by
          gcongr
      _ = SR / ((K N : ℝ) * N) * (L / Real.log y) ^ 2 + (4 * L⁻¹ ^ 2 + 4 * (L ^ 2 / N)) := by
          rw [hy]; field_simp; ring

/-- `leaf_corollary1` of `DecompJ610`, statement identical, `Corollary1`, from the two leaves. -/
theorem leaf_corollary1_of_leaves : Corollary1 := by
  intro K hK hJ
  exact leaf_rg_of_Rg_interval K hK (leaf_sum_Rg_interval_asymp K hK hJ)

end LeanLab.GoldbachGaps.Feed1122Cor1
