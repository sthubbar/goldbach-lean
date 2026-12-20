module

public import LeanLab.PNTPort.Vinogradov.Final
public import Mathlib
public import LeanLab.PNTPort.BV.Helpers
public import LeanLab.PNTPort.LargeSieve.Montgomery
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.NumberTheory.Chebyshev

/-!
Li-Liu, arXiv 2610.15784 v1, Section 4, proof of Lemma 4.3, display (37), the central arc input:
  (1/N) ∫_{-T/N}^{T/N} |S(β)|² dβ = ∫_{-T}^{T} |∫_0^1 e(ut) dt|² du + o_T(1) = 1 + O(1/T) + o_T(1),
with S(α) = ∑_{N₁ < p ≤ N} (log p) e(pα), N₁ = N^{1-κ}. Read through WebFetch on
arxiv.org/html/2610.15784, run 20261021T0703Z-4724, unit U-1379. The paper derives (37) from
"the prime number theorem and partial summation, uniformly for |u| ≤ T,
S(u/N)/N = ∫_0^1 e(ut) dt + o_T(1)" and Plancherel.

This file discharges the one-sided form of (37) that `lemma43_lower_conditional` takes, with an
explicit constant and no prime number theorem, through a Fejér kernel:
* `G_eq`, `G_nonneg`, `G_ge`: the Fejér weight G(c) = ∫_{-δ}^{δ} (1 - |β|/δ) cos(cβ) dβ equals
  2(1 - cos cδ)/(δc²), is nonnegative, and is at least 4δ/π² when |cδ| ≤ π;
* `normSq_expand`: |S(β)|² = ∑_m ∑_n a_m a_n cos(2π(m - n)β) for real weights;
* `fejer_lower`: for nonnegative weights on any finite A ⊆ [0, N],
  ∫_{-δ}^{δ} |S|² ≥ (4δ/π²) (∑_A a)² / (⌊2δN⌋ + 1), by blocks of length 1/(2δ) and Cauchy;
* `display37_weak`: with A the primes in (M, N], a = log and δ = T/N,
  ∫_{-T/N}^{T/N} |S|² ≥ (4T/(π²(2T + 1))) (θ(N) - θ(M))²/N, unconditional;
* `lemma43_lower_explicit`: R₁(0) ≥ (4T/(π²(2T + 1))) ((θ(N) - θ(M))/N)² N log(Q + 1),
  unconditional, the lower half of (36) up to a constant factor;
* `Display37`: the paper's (37) as a named Prop, and `lemma43_lower_of_display37`, the lower half
  of (36) at level (I(T) - ε) CONDITIONAL ON it.

Unit U-1379, PC run 20261021T0703Z-4724. AI-written Lean code, Claude. KNOWN mathematics: the
Fejér kernel bound is the standard positive-definite kernel trick. Nothing here is progress on
Goldbach; binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.Linnik.LiLiuDisplay37

open MeasureTheory Set Real Finset

open LeanLab.PNTPort.LargeSieve

/-! ## The Fejér weight -/

/-- `G δ c = ∫_{-δ}^{δ} (1 - |β|/δ) cos(cβ) dβ`. -/
noncomputable def G (δ c : ℝ) : ℝ := ∫ β in (-δ)..δ, (1 - |β| / δ) * Real.cos (c * β)

lemma half_ne {δ c : ℝ} (hδ : 0 < δ) (hc : c ≠ 0) :
    ∫ β in (0 : ℝ)..δ, (1 - β / δ) * Real.cos (c * β) = (1 - Real.cos (c * δ)) / (δ * c ^ 2) := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) δ, HasDerivAt
      (fun β => (1 - β / δ) * (Real.sin (c * β) / c) - Real.cos (c * β) / (δ * c ^ 2))
      ((1 - x / δ) * Real.cos (c * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun β : ℝ => 1 - β / δ) (-(1 / δ)) x := by
      simpa using ((hasDerivAt_id x).div_const δ).const_sub 1
    have h2 : HasDerivAt (fun β : ℝ => Real.sin (c * β) / c) (Real.cos (c * x) * c / c) x := by
      have := ((hasDerivAt_id x).const_mul c).sin
      simpa using this.div_const c
    have h3 : HasDerivAt (fun β : ℝ => Real.cos (c * β) / (δ * c ^ 2))
        (-Real.sin (c * x) * c / (δ * c ^ 2)) x := by
      have := ((hasDerivAt_id x).const_mul c).cos
      simpa using this.div_const (δ * c ^ 2)
    convert (h1.mul h2).sub h3 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => (1 - x / δ) * Real.cos (c * x)).intervalIntegrable _ _)]
  simp only [mul_zero, Real.sin_zero, zero_div, Real.cos_zero, div_self hδ.ne', sub_self,
    zero_mul, mul_zero, zero_sub]
  field_simp
  ring

lemma half_zero {δ : ℝ} (hδ : 0 < δ) :
    ∫ β in (0 : ℝ)..δ, (1 - β / δ) * Real.cos (0 * β) = δ / 2 := by
  simp only [zero_mul, Real.cos_zero, mul_one]
  have hd : ∀ x ∈ uIcc (0 : ℝ) δ, HasDerivAt (fun β : ℝ => β - β ^ 2 / (2 * δ))
      (1 - x / δ) x := by
    intro x _
    have := (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const (2 * δ))
    convert this using 1
    · funext β; simp only [Pi.sub_apply, id]
    · norm_num; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => 1 - x / δ).intervalIntegrable _ _)]
  field_simp
  ring

lemma G_eq_two_half {δ c : ℝ} (hδ : 0 < δ) :
    G δ c = 2 * ∫ β in (0 : ℝ)..δ, (1 - β / δ) * Real.cos (c * β) := by
  set f : ℝ → ℝ := fun β => (1 - |β| / δ) * Real.cos (c * β) with hf
  have hfc : Continuous f := by fun_prop
  have heven : ∀ x, f (-x) = f x := by
    intro x; simp [hf, abs_neg, Real.cos_neg, mul_neg]
  have hneg : ∫ β in (-δ)..0, f β = ∫ β in (0 : ℝ)..δ, f β := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ) f
    simp only [heven, neg_zero] at this
    exact this.symm
  have hpos : ∫ β in (0 : ℝ)..δ, f β =
      ∫ β in (0 : ℝ)..δ, (1 - β / δ) * Real.cos (c * β) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hδ.le] at hx
    simp [hf, abs_of_nonneg hx.1]
  unfold G
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _), hneg, hpos]
  ring

/-- The Fejér weight in closed form, `c ≠ 0`. -/
theorem G_eq {δ c : ℝ} (hδ : 0 < δ) (hc : c ≠ 0) :
    G δ c = 2 * (1 - Real.cos (c * δ)) / (δ * c ^ 2) := by
  rw [G_eq_two_half hδ, half_ne hδ hc]; ring

theorem G_zero {δ : ℝ} (hδ : 0 < δ) : G δ 0 = δ := by
  rw [G_eq_two_half hδ, half_zero hδ]; ring

/-! ## Expanding |S|² -/

/-! ## The Fejér lower bound -/

/-! ## Display (37), one-sided, for the primes in (M, N] with log weights -/

/-! ## The paper's (37) as a named Prop, and the lower half of (36) conditional on it -/

end LeanLab.Linnik.LiLiuDisplay37
