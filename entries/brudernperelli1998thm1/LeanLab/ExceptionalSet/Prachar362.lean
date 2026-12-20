module

public import LeanLab.PNTPort.BV.TypeI
public import LeanLab.PNTPort.DirichletZF.Growth
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
Knapowski 1962 page 176, last display.
Reindex the weighted divisor sum. Apply the harmonic estimate to the small
divisors and partial summation to the large divisors. The two Dirichlet series
tails give the value and derivative at one.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.Prachar362

open Filter Finset Topology

/-- Knapowski page 176, last display. A finite weighted character tail is bounded by
twice the modulus times the initial weight. -/
private theorem character_weighted_tail_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (k n : ℕ) (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j) :
    ‖∑ i ∈ range n, (w i : ℂ) * χ ((k + i : ℕ) : ZMod q)‖ ≤ w 0 * (2 * q) := by
  let a : ℕ → ℂ := fun i => χ ((k + i : ℕ) : ZMod q)
  have hpartial : ∀ m, ‖∑ i ∈ range m, a i‖ ≤ (2 * q : ℝ) := by
    intro m
    have heq :
        ∑ i ∈ range m, a i =
          (∑ i ∈ range (k + m), χ (i : ZMod q)) - ∑ i ∈ range k, χ (i : ZMod q) := by
      rw [Finset.sum_range_add]
      simp [a]
    rw [heq]
    have h := (norm_sub_le _ _).trans (add_le_add
      (LeanLab.PNTPort.DirichletZF.norm_sum_range_le hχ (k+m))
      (LeanLab.PNTPort.DirichletZF.norm_sum_range_le hχ k))
    linarith
  change ‖∑ i ∈ range n, (w i : ℂ) * a i‖ ≤ _
  cases n with
  | zero => simp [mul_nonneg (hw0 _) (show (0 : ℝ) ≤ 2 * q by positivity)]
  | succ n =>
    simp only [← Complex.real_smul]
    rw [Finset.sum_range_by_parts, Nat.succ_sub_one]
    have hpre : ‖w n • ∑ i ∈ range (n + 1), a i‖ ≤ w n * (2 * q : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 n)]
      exact mul_le_mul_of_nonneg_left (hpartial _) (hw0 n)
    have hterm (j : ℕ) :
        ‖(w (j + 1) - w j) • ∑ i ∈ range (j + 1), a i‖ ≤
          (w j - w (j + 1)) * (2 * q : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hw (Nat.le_succ j))), neg_sub]
      exact mul_le_mul_of_nonneg_left (hpartial _) (sub_nonneg.mpr (hw (Nat.le_succ j)))
    have hsum := (norm_sum_le (range n) (fun j =>
      (w (j + 1) - w j) • ∑ i ∈ range (j + 1), a i)).trans
      (sum_le_sum fun j _ => hterm j)
    rw [← Finset.sum_mul, Finset.sum_range_sub'] at hsum
    have h := (norm_sub_le _ _).trans (add_le_add hpre hsum)
    linarith

/-- Knapowski page 176, last display. The finite tail bound persists to the limit for
a summable series. -/
private theorem character_weighted_tsum_tail_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (k : ℕ) (f : ℕ → ℂ) (hf : Summable f)
    (w : ℕ → ℝ) (hw : Antitone w) (hw0 : ∀ j, 0 ≤ w j)
    (hfw : ∀ i, f (k + i) = (w i : ℂ) * χ ((k + i : ℕ) : ZMod q)) :
    ‖(∑' n, f n) - ∑ i ∈ range k, f i‖ ≤ w 0 * (2 * q) := by
  have hshift : Summable (fun i : ℕ => f (k+i)) :=
    hf.comp_injective (fun _ _ h => Nat.add_left_cancel h)
  have hlimit := hshift.hasSum.tendsto_sum_nat.norm
  have htail : ‖∑' i, f (k+i)‖ ≤ w 0 * (2 * q : ℝ) :=
    le_of_tendsto' hlimit (fun n => by
      simp only [hfw]
      exact character_weighted_tail_norm χ hχ k n w hw hw0)
  rw [← hf.sum_add_tsum_nat_add k, add_sub_cancel_left]
  simpa [Nat.add_comm] using htail

open Real

/-- Knapowski page 176, last display. The weight for the L derivative decreases above
three for exponents at least one. -/
private theorem log_rpow_neg_antitoneOn (s : ℝ) (hs : 1 ≤ s) :
    AntitoneOn (fun x : ℝ => Real.log x * x ^ (-s)) (Set.Ici 3) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (3 : ℝ))
  · intro x hx
    have hx0 : 0 < x := by
      have : 3 ≤ x := hx
      linarith
    exact ((Real.continuousAt_log hx0.ne').mul
      (Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne'))).continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx3 : 3 < x := hx
    have hx0 : 0 < x := by linarith
    exact ((Real.hasDerivAt_log hx0.ne').mul
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    have hx3 : 3 < x := hx
    have hx0 : 0 < x := by linarith
    have hlog : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le hx0).mpr (by linarith [Real.exp_one_lt_d9])
    have hder : HasDerivAt (fun t : ℝ => Real.log t * t ^ (-s))
        (x⁻¹ * x ^ (-s) + Real.log x * (-s * x ^ (-s - 1))) x :=
      (Real.hasDerivAt_log hx0.ne').mul (Real.hasDerivAt_rpow_const (Or.inl hx0.ne'))
    rw [hder.deriv]
    have hpow : x ^ (-s) = x ^ (-s - 1) * x := by
      calc x ^ (-s) = x ^ (-s - 1 + 1) := by ring_nf
        _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
    rw [hpow]
    have hlogprod : 1 ≤ s * Real.log x := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hlog)]
    have hid : x⁻¹ * (x ^ (-s - 1) * x) + Real.log x * (-s * x ^ (-s - 1)) =
        (1 - s * Real.log x) * x ^ (-s - 1) := by field_simp [hx0.ne']; ring
    rw [hid]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)

/-- Knapowski page 176, last display. Pass a uniform series tail bound to one by
continuity from the right. -/
private theorem bound_at_one_of_right
    (G : ℂ → ℂ) (hG : ContinuousAt G 1) (f : ℕ → ℂ) (k : ℕ) (C : ℝ)
    (hRight : ∀ s : ℝ, 1 < s →
      ‖G s - ∑ i ∈ range k, LSeries.term f s i‖ ≤ C) :
    ‖G 1 - ∑ i ∈ range k, LSeries.term f 1 i‖ ≤ C := by
  have hsum : ContinuousAt (fun s : ℂ => ∑ i ∈ range k, LSeries.term f s i) 1 := by
    clear hRight
    induction k with
    | zero => simpa using (continuousAt_const : ContinuousAt (fun _ : ℂ => (0 : ℂ)) 1)
    | succ k ih =>
      simp only [sum_range_succ]
      exact ih.add (LSeries.hasDerivAt_term f k 1).continuousAt
  have hc : ContinuousAt (fun s : ℝ => ‖G s - ∑ i ∈ range k, LSeries.term f s i‖) 1 := by
    simpa [Function.comp_def, Pi.sub_apply] using
      ((hG.sub hsum).norm.comp_of_eq Complex.continuous_ofReal.continuousAt (by norm_num))
  exact le_of_tendsto hc.continuousWithinAt
    (Filter.Eventually.mono (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1) hRight)

/-- Knapowski page 176, last display. Cut off the character series for its L value at
one. -/
private theorem character_reciprocal_tail_at_one {q k : ℕ} [NeZero q] (hk : 1 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖χ.LFunction 1 - ∑ i ∈ range k, LSeries.term (fun n : ℕ => χ (n : ZMod q)) 1 i‖ ≤
      (k : ℝ)⁻¹ * (2 * q) := by
  apply bound_at_one_of_right χ.LFunction (χ.differentiable_LFunction hχ 1).continuousAt
  intro s hs
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  let f : ℕ → ℂ := fun n => χ (n : ZMod q)
  let w : ℕ → ℝ := fun i => ((k + i : ℕ) : ℝ) ^ (-s)
  have hw : Antitone w := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos
      (by exact_mod_cast (show 0 < k + i by omega))
      (by exact_mod_cast Nat.add_le_add_left hij k) (by linarith)
  have hw0 : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hfw (i : ℕ) : LSeries.term f (s : ℂ) (k + i) =
      (w i : ℂ) * χ ((k + i : ℕ) : ZMod q) := by
    rw [LSeries.term_of_ne_zero (show k + i ≠ 0 by omega)]
    dsimp [w, f]
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg]
    push_cast
    rw [div_eq_mul_inv, mul_comm]
  have H := character_weighted_tsum_tail_norm χ hχ k (LSeries.term f (s : ℂ))
    ((DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hsC) w hw hw0 hfw
  rw [DirichletCharacter.LFunction_eq_LSeries χ hsC]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa [w, Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hk : (1 : ℝ) ≤ k) (show -s ≤ -1 by linarith)

/-- Knapowski page 176, last display. Cut off the logarithm weighted character series
for the derivative at one. -/
private theorem character_log_reciprocal_tail_at_one {q k : ℕ} [NeZero q] (hk : 3 ≤ k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖-deriv χ.LFunction 1 -
      ∑ i ∈ range k, LSeries.term (LSeries.logMul (fun n : ℕ => χ (n : ZMod q))) 1 i‖ ≤
      (Real.log k / k) * (2 * q) := by
  apply bound_at_one_of_right (fun s => -deriv χ.LFunction s)
    ((χ.differentiable_LFunction hχ).deriv 1).continuousAt.neg
  intro s hs
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  let f : ℕ → ℂ := fun n => χ (n : ZMod q)
  let w : ℕ → ℝ := fun i => Real.log ((k + i : ℕ) : ℝ) * ((k + i : ℕ) : ℝ) ^ (-s)
  have hw : Antitone w := fun i j hij => log_rpow_neg_antitoneOn s hs.le
    (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ k + i by omega)))
    (Set.mem_Ici.mpr (by exact_mod_cast (show 3 ≤ k + j by omega)))
    (by exact_mod_cast Nat.add_le_add_left hij k)
  have hw0 : ∀ i, 0 ≤ w i := fun i => mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hfw (i : ℕ) : LSeries.term (LSeries.logMul f) (s : ℂ) (k + i) =
      (w i : ℂ) * χ ((k + i : ℕ) : ZMod q) := by
    rw [LSeries.term_of_ne_zero (show k + i ≠ 0 by omega)]
    dsimp [w, f, LSeries.logMul]
    rw [Complex.ofReal_mul, Complex.ofReal_log (by positivity), Complex.ofReal_cpow (by positivity),
      Complex.ofReal_neg, Complex.cpow_neg, div_eq_mul_inv]
    push_cast
    ring
  have hsA : LSeries.abscissaOfAbsConv f < (s : ℂ).re := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q) χ]
    exact_mod_cast hsC
  have H := character_weighted_tsum_tail_norm χ hχ k (LSeries.term (LSeries.logMul f) (s : ℂ))
    (LSeriesSummable_logMul_of_lt_re hsA) w hw hw0 hfw
  rw [DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hsC, LSeries_deriv hsA, neg_neg]
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega)) (show -s ≤ -1 by linarith)
  simpa [w, Real.rpow_neg_one, div_eq_mul_inv] using
    mul_le_mul_of_nonneg_left hpow (Real.log_natCast_nonneg k)
open Real

/-- Knapowski page 176, last display. The harmonic number at the floor differs from
the logarithm plus Euler's constant by at most twice the reciprocal. -/
private theorem harmonic_floor_log_error (x : ℝ) (hx : 1 ≤ x) :
    |(harmonic ⌊x⌋₊ : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x := by
  let n : ℕ := ⌊x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnlo : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnhi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hx0 : 0 < x := by linarith
  have hlow := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hhigh := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hnne : n ≠ 0 := by omega
  rw [Real.eulerMascheroniSeq', ite_eq_right hnne] at hlow
  rw [Real.eulerMascheroniSeq] at hhigh
  have hlog1 := Real.log_le_log hn0 hnlo
  have hlog2 := Real.log_le_log hx0 hnhi.le
  have hgap : Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ) + 1) / n)
    have hiden : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    exact h.trans_eq hiden
  have hscale : 1 / (n : ℝ) ≤ 2 / x := by
    rw [div_le_div_iff₀ hn0 hx0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  change |(harmonic n : ℝ) - (Real.log x + Real.eulerMascheroniConstant)| ≤ 2 / x
  apply abs_le.mpr
  constructor <;> linarith only [hlow, hhigh, hlog1, hlog2, hgap, hscale]
open Finset

/-- Knapowski page 176, last display. Reindex the divisor sum to expose the finite
harmonic weight. -/
private theorem weighted_divisor_sum_harmonic (f : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, f d) / (n : ℝ)) =
      ∑ d ∈ Icc 1 ⌊x⌋₊, f d / (d : ℝ) * (harmonic ⌊x / (d : ℝ)⌋₊ : ℝ) := by
  calc
    _ = ∑ n ∈ Icc 1 ⌊x⌋₊, ∑ p ∈ n.divisorsAntidiagonal,
        f p.1 / ((p.1 * p.2 : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro n _
      rw [sum_div, Nat.sum_divisorsAntidiagonal (fun a b => f a / ((a * b : ℕ) : ℝ))]
      apply sum_congr rfl
      intro d hd
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
    _ = ∑ d ∈ Icc 1 ⌊x⌋₊, ∑ k ∈ Icc 1 (⌊x⌋₊ / d), f d / ((d * k : ℕ) : ℝ) :=
      LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal _ _
    _ = _ := by
      apply sum_congr rfl
      intro d _
      rw [Nat.floor_div_natCast, harmonic_eq_sum_Icc]
      push_cast
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring

/-- Knapowski page 176, last display. The harmonic numbers increase with the cutoff. -/
private theorem harmonic_mono_cast : Monotone (fun k : ℕ => (harmonic k : ℝ)) := by
  intro a b hab
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) (fun _ _ _ => by positivity)

/-- Knapowski page 176, last display. The harmonic weight is nonnegative. -/
private theorem harmonic_cast_nonneg (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  exact (by simp : (0 : ℝ) ≤ harmonic 0).trans (harmonic_mono_cast (Nat.zero_le n))

/-- Knapowski page 176, last display. Respecting the harmonic weight on the large
divisors gives a modulus uniform tail bound. -/
private theorem harmonic_character_tail {q k N : ℕ} [NeZero q] (hk : 0 < k)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x : ℝ) (hx : 1 ≤ x) :
    |∑ i ∈ Ico k (N + 1),
        (χ (i : ZMod q)).re / (i : ℝ) * (harmonic ⌊x / (i : ℝ)⌋₊ : ℝ)| ≤
      ((1 + Real.log x) / k) * (2 * q) := by
  let w : ℕ → ℝ := fun i => (harmonic ⌊x / ((k + i : ℕ) : ℝ)⌋₊ : ℝ) / ((k + i : ℕ) : ℝ)
  have hw0 (i : ℕ) : 0 ≤ w i := div_nonneg (harmonic_cast_nonneg _) (by positivity)
  have hw : Antitone w := by
    intro i j hij
    have hki : (0 : ℝ) < ((k + i : ℕ) : ℝ) :=
      by exact_mod_cast (show 0 < k + i by omega)
    have hkj : ((k + i : ℕ) : ℝ) ≤ ((k + j : ℕ) : ℝ) :=
      by exact_mod_cast Nat.add_le_add_left hij k
    exact (div_le_div_of_nonneg_right (harmonic_mono_cast
      (Nat.floor_le_floor (div_le_div_of_nonneg_left (by linarith) hki hkj))) hki.le).trans'
      (by
        exact div_le_div_of_nonneg_left (harmonic_cast_nonneg _) hki hkj)
  have hwH : w 0 ≤ (1 + Real.log x) / k := by
    simp only [w, Nat.add_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (harmonic_mono_cast (Nat.floor_le_floor ((div_le_self (by linarith) hkR)))).trans
      (harmonic_floor_le_one_add_log x hx)
  have h := character_weighted_tail_norm χ hχ k (N + 1 - k) w hw hw0
  have hreal := (Complex.abs_re_le_norm _).trans (h.trans
    (mul_le_mul_of_nonneg_right hwH (by positivity)))
  rw [Complex.re_sum] at hreal
  rw [sum_Ico_eq_sum_range]
  convert hreal using 2
  apply sum_congr rfl
  intro i _
  simp only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Knapowski page 176, last display. At one, take the real part of a finite Dirichlet
series. -/
private theorem re_partial_terms_one (f : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i ∈ range k, LSeries.term f 1 i).re =
      ∑ i ∈ Icc 1 (k - 1), (f i).re / (i : ℝ) := by
  have hRange : range k = insert 0 (Icc 1 (k - 1)) := by
    ext i
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hRange, sum_insert (by simp), LSeries.term_zero, zero_add, Complex.re_sum]
  apply sum_congr rfl
  intro i hi
  rw [LSeries.term_of_ne_zero (by have := (mem_Icc.mp hi).1; omega), Complex.cpow_one,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re]

/-- Knapowski page 176, last display, cited to Prachar page 362. The error is uniform
in the modulus and nonprincipal character. Euler's constant supplies the constant in
the main term. -/
theorem uniform_character_divisor_weight {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (x : ℝ) (hx : 2 ≤ x) :
    |(∑ n ∈ Icc 1 ⌊x⌋₊, (∑ d ∈ n.divisors, (χ (d : ZMod q)).re) / (n : ℝ)) -
        (χ.LFunction 1 * ((Real.log x + Real.eulerMascheroniConstant : ℝ) : ℂ) +
          deriv χ.LFunction 1).re| ≤ 30 * q * Real.log x / Real.sqrt x := by
  let k := max 3 (⌊Real.sqrt x⌋₊ + 1)
  let N := ⌊x⌋₊
  let c := Real.log x + Real.eulerMascheroniConstant
  let v : ℕ → ℝ := fun d => (χ (d : ZMod q)).re / (d : ℝ)
  let H : ℕ → ℝ := fun d => harmonic ⌊x / (d : ℝ)⌋₊
  let S := ∑ d ∈ Icc 1 (k - 1), v d
  let T := ∑ d ∈ Icc 1 (k - 1), Real.log d * v d
  have hx0 : 0 < x := by linarith
  have hroot : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hroot1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr (by linarith)
  have hroot2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
  have hrootx : Real.sqrt x ≤ x := by nlinarith
  have hk : 3 ≤ k := le_max_left _ _
  have hsk : Real.sqrt x ≤ k := (Nat.lt_floor_add_one _).le.trans (by
    exact_mod_cast (show ⌊Real.sqrt x⌋₊ + 1 ≤ k from le_max_right _ _))
  have hkupper : ((k - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt x := by
    have hfloor := Nat.floor_le hroot.le
    rcases le_total 3 (⌊Real.sqrt x⌋₊ + 1) with h | h
    · simpa [k, max_eq_right h] using hfloor.trans (by linarith)
    · simp [k, max_eq_left h]
      linarith
  have hkN : k - 1 ≤ N := by
    dsimp [k, N]
    have h1 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
    have h2 := Nat.floor_le_floor hrootx
    omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkinv : 1 / (k : ℝ) ≤ 1 / Real.sqrt x := one_div_le_one_div_of_le hroot hsk
  have hkx : (k : ℝ) ≤ 2 * x := by
    have hkn : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show k ≤ N + 1 by omega)
    push_cast at hkn
    have hN : (N : ℝ) ≤ x := Nat.floor_le hx0.le
    linarith
  have hxlog : (1 / 2 : ℝ) ≤ Real.log x := by
    have hx2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith [Real.log_two_gt_d9]
  have hck : 0 ≤ c := by
    dsimp [c]
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hcx : c ≤ 3 * Real.log x := by
    dsimp [c]
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hlogk : Real.log k ≤ 2 * Real.log x := by
    have h := Real.log_le_log hkR hkx
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have hq : (1 : ℝ) ≤ q :=
    by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hSq : |S - (χ.LFunction 1).re| ≤ (1 / (k : ℝ)) * (2 * q) := by
    have hm := Complex.abs_re_le_norm (χ.LFunction 1 -
      ∑ i ∈ range k, LSeries.term (fun n : ℕ => χ (n : ZMod q)) 1 i)
    rw [Complex.sub_re, re_partial_terms_one _ _ (by omega), abs_sub_comm] at hm
    exact hm.trans (by simpa [one_div, S, v] using
      character_reciprocal_tail_at_one (show 1 ≤ k by omega) χ hχ)
  have hTq : |T + (deriv χ.LFunction 1).re| ≤ (Real.log k / k) * (2 * q) := by
    have hEq : (∑ i ∈ Icc 1 (k - 1),
        (LSeries.logMul (fun n : ℕ => χ (n : ZMod q)) i).re / (i : ℝ)) = T := by
      apply sum_congr rfl
      intro i _
      dsimp [T, v, LSeries.logMul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    have hm := Complex.abs_re_le_norm (-deriv χ.LFunction 1 -
      ∑ i ∈ range k, LSeries.term (LSeries.logMul (fun n : ℕ => χ (n : ZMod q))) 1 i)
    rw [Complex.sub_re, Complex.neg_re, re_partial_terms_one _ _ (by omega), hEq,
      show -(deriv χ.LFunction 1).re - T = -(T + (deriv χ.LFunction 1).re) by ring,
      abs_neg] at hm
    exact hm.trans (character_log_reciprocal_tail_at_one hk χ hχ)
  have hlo : |(∑ d ∈ Icc 1 (k - 1), v d * H d) - (c * S - T)| ≤
      2 * ((k - 1 : ℕ) : ℝ) / x := by
    have hEq : (∑ d ∈ Icc 1 (k - 1), v d * H d) - (c * S - T) =
        ∑ d ∈ Icc 1 (k - 1), v d * (H d - (Real.log (x / d) + Real.eulerMascheroniConstant)) := by
      dsimp [S, T]
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      rw [Real.log_div hx0.ne' hd0.ne']
      dsimp [c]
      ring
    rw [hEq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm (d : ℕ) (hd : d ∈ Icc 1 (k - 1)) :
        |v d * (H d - (Real.log (x / d) + Real.eulerMascheroniConstant))| ≤ 2 / x := by
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
      have hdN : (d : ℝ) ≤ x :=
        (by exact_mod_cast (mem_Icc.mp hd).2.trans hkN : (d : ℝ) ≤ N).trans (Nat.floor_le hx0.le)
      have hχd := (Complex.abs_re_le_norm _).trans (DirichletCharacter.norm_le_one χ (d : ZMod q))
      have hh := harmonic_floor_log_error (x / d) ((one_le_div hd0).mpr hdN)
      rw [abs_mul]
      have hv : |v d| ≤ 1 / d := by
        rw [show v d = (χ (d : ZMod q)).re / (d : ℝ) by rfl, abs_div, abs_of_pos hd0]
        exact div_le_div_of_nonneg_right hχd hd0.le
      apply (mul_le_mul hv hh (abs_nonneg _) (by positivity)).trans
      field_simp [hx0.ne', hd0.ne']
      norm_num
    apply (sum_le_sum hterm).trans
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel]
    simp only [nsmul_eq_mul]
    ring_nf
    exact le_rfl
  rw [weighted_divisor_sum_harmonic]
  change |(∑ d ∈ Icc 1 N, v d * H d) -
    (χ.LFunction 1 * (c : ℂ) + deriv χ.LFunction 1).re| ≤ _
  have hsplit : (∑ d ∈ Icc 1 N, v d * H d) =
      (∑ d ∈ Icc 1 (k - 1), v d * H d) + ∑ d ∈ Ico k (N + 1), v d * H d := by
    classical
    rw [← Finset.sum_union]
    · congr 1
      ext d
      simp only [mem_union, mem_Icc, mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro d hd hd'
      have := (mem_Icc.mp hd).2
      have := (mem_Ico.mp hd').1
      omega
  rw [hsplit]
  have hhi := harmonic_character_tail (N := N) (show 0 < k by omega) χ hχ x (by linarith)
  change |∑ d ∈ Ico k (N + 1), v d * H d| ≤ _ at hhi
  have hmain : (χ.LFunction 1 * (c : ℂ) + deriv χ.LFunction 1).re =
      c * (χ.LFunction 1).re + (deriv χ.LFunction 1).re := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  rw [hmain]
  have htotal :
    |(∑ d ∈ Icc 1 (k - 1), v d * H d) + (∑ d ∈ Ico k (N + 1), v d * H d) -
        (c * (χ.LFunction 1).re + (deriv χ.LFunction 1).re)| ≤
      (2 * ((k - 1 : ℕ) : ℝ) / x + ((1 + Real.log x) / k) * (2 * q)) +
        c * ((1 / (k : ℝ)) * (2 * q)) + (Real.log k / k) * (2 * q) := by
    rw [show (∑ d ∈ Icc 1 (k - 1), v d * H d) + (∑ d ∈ Ico k (N + 1), v d * H d) -
        (c * (χ.LFunction 1).re + (deriv χ.LFunction 1).re) =
      (((∑ d ∈ Icc 1 (k - 1), v d * H d) - (c*S - T)) + (∑ d ∈ Ico k (N + 1), v d * H d)) +
      c * (S - (χ.LFunction 1).re) - (T + (deriv χ.LFunction 1).re) by ring]
    have sub_triangle (a b : ℝ) : |a - b| ≤ |a| + |b| := by
      simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le a (-b))
    refine (sub_triangle _ _).trans (add_le_add ?_ hTq)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hlo hhi)) ?_)
    rw [abs_mul, abs_of_nonneg hck]
    exact mul_le_mul_of_nonneg_left hSq hck
  refine htotal.trans ?_
  have hb1 : 2 * ((k - 1 : ℕ) : ℝ) / x ≤ (8 * q * Real.log x) / Real.sqrt x := by
    rw [div_le_div_iff₀ hx0 hroot]
    have he : 2 * ((k - 1 : ℕ) : ℝ) * Real.sqrt x ≤ 4 * x := by nlinarith [mul_le_mul_of_nonneg_right hkupper hroot.le]
    have he' : 4 * x ≤ (8 * q * Real.log x) * x := by
      apply mul_le_mul_of_nonneg_right _ hx0.le
      nlinarith [mul_le_mul_of_nonneg_right hq (show 0 ≤ Real.log x by linarith)]
    exact he.trans he'
  have hb2 : ((1 + Real.log x) / (k : ℝ)) * (2 * q) ≤ (6 * q * Real.log x) / Real.sqrt x := by
    have hk' := mul_le_mul hkinv (show 1 + Real.log x ≤ 3 * Real.log x by linarith)
      (show 0 ≤ 1 + Real.log x by linarith) (by positivity : 0 ≤ 1 / Real.sqrt x)
    convert mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ 2 * q by positivity) using 1 <;> ring
  have hb3 : c * ((1 / (k : ℝ)) * (2 * q)) ≤ (6 * q * Real.log x) / Real.sqrt x := by
    have hk' := mul_le_mul hkinv hcx hck (by positivity : 0 ≤ 1 / Real.sqrt x)
    convert mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ 2 * q by positivity) using 1 <;> ring
  have hb4 : (Real.log k / (k : ℝ)) * (2 * q) ≤ (4 * q * Real.log x) / Real.sqrt x := by
    have hk' := mul_le_mul hkinv hlogk (Real.log_natCast_nonneg k) (by positivity : 0 ≤ 1 / Real.sqrt x)
    convert mul_le_mul_of_nonneg_right hk' (show (0 : ℝ) ≤ 2 * q by positivity) using 1 <;> ring
  have hlast : 0 ≤ (q : ℝ) * Real.log x / Real.sqrt x := by positivity
  simp only [div_eq_mul_inv] at hb1 hb2 hb3 hb4 hlast ⊢
  linarith only [hb1, hb2, hb3, hb4, hlast]

end LeanLab.ExceptionalSet.Prachar362
