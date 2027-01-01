module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.Tactic

/-!
The Laplace transform of the reciprocal Möbius sum. With a positive real part
and imaginary part equal to the Fourier frequency, it is the transform in the
sharp cutoff energy route for Dress, Iwaniec and Tenenbaum 1983.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory Set
open scoped ArithmeticFunction.Moebius FourierTransform

/-- The reciprocal Möbius sum up to a real cutoff. -/
noncomputable def grahamReciprocalMobius (u : ℝ) : ℂ :=
    ∑ n ∈ Finset.Ioc 0 ⌊u⌋₊, (μ n : ℂ) / n

/-- The reciprocal Möbius sum on the logarithmic scale with exponential damping. -/
noncomputable def grahamDampedMobius (ε v : ℝ) : ℂ :=
    grahamReciprocalMobius (Real.exp v) * Complex.exp (-(ε : ℂ) * v)

/-- The Laplace integral of the reciprocal Möbius sum is the product of the
reciprocal shifted zeta function and the half-line integration factor. -/
theorem graham_moebius_laplace {s : ℂ} (hs : 0 < s.re) :
    (∫ v : ℝ, (∑ n ∈ Finset.Ioc 0 ⌊Real.exp v⌋₊, (μ n : ℂ) / n) *
      Complex.exp (-s * v)) = 1 / (s * riemannZeta (1 + s)) := by
  let a (n : ℕ) : ℂ := μ n
  let w (n : ℕ) : ℂ := a n / n
  let F (n : ℕ) := (Set.Ici (Real.log n)).indicator
    (fun v : ℝ ↦ w n * Complex.exp (-s * v))
  have hneg : (-s).re < 0 := by simpa using hs
  have hre : 1 < (1 + s).re := by simpa using hs
  have hterm (n : ℕ) :
      w n * Complex.exp (-s * (Real.log n : ℂ)) = LSeries.term a (1 + s) n := by
    by_cases hn : n = 0
    · subst n
      simp [w]
    · have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_add 1 s hnc, Complex.cpow_one]
      rw [Complex.ofReal_log (Nat.cast_nonneg n), mul_comm (-s)]
      push_cast
      rw [← Complex.cpow_def_of_ne_zero hnc (-s), Complex.cpow_neg]
      simp [w, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hFint (n : ℕ) : Integrable (F n) := by
    apply (integrable_indicator_iff measurableSet_Ici).2
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi hneg (Real.log n)).const_mul _
  have hnorm (n : ℕ) :
      (∫ v, ‖F n v‖) = ‖LSeries.term a (1 + s) n‖ / s.re := by
    simp only [F, norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re]
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hs)]
    rw [← hterm n, norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re, div_eq_mul_inv, mul_assoc, inv_neg, neg_mul_neg]
  have habs : Summable (fun n ↦ ‖LSeries.term a (1 + s) n‖) :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre).norm
  have hsum : Summable (fun n ↦ ∫ v, ‖F n v‖) := by
    simpa only [hnorm] using habs.div_const s.re
  have hFi (n : ℕ) : (∫ v, F n v) = LSeries.term a (1 + s) n / s := by
    simp only [F, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi hneg]
    simp only [neg_div_neg_eq, ← mul_div_assoc, hterm]
  have hsupport (n : ℕ) (v : ℝ) (hn : n ≠ 0) :
      v ∈ Set.Ici (Real.log n) ↔ n ∈ Finset.Ioc 0 ⌊Real.exp v⌋₊ := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [Set.mem_Ici, Finset.mem_Ioc, Nat.pos_of_ne_zero hn, true_and,
      Nat.le_floor_iff' hn, Real.log_le_iff_le_exp hnpos]
  have hp (v : ℝ) :
      (∑' n, F n v) = (∑ n ∈ Finset.Ioc 0 ⌊Real.exp v⌋₊, w n) * Complex.exp (-s * v) := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp v⌋₊), sum_mul]
    · apply sum_congr rfl
      intro n hn
      have hn0 := (Finset.mem_Ioc.mp hn).1.ne'
      exact Set.indicator_of_mem ((hsupport n v hn0).2 hn) _
    · intro n hn
      by_cases hn0 : n = 0
      · subst n
        simp [F, w, Set.indicator_apply]
      · exact Set.indicator_of_notMem (fun hv ↦ hn ((hsupport n v hn0).1 hv)) _
  have hseries : LSeries a (1 + s) = (riemannZeta (1 + s))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← LSeries_one_eq_riemannZeta hre]
    exact LSeries_one_mul_Lseries_moebius hre
  change (∫ v, (∑ n ∈ Finset.Ioc 0 ⌊Real.exp v⌋₊, w n) * Complex.exp (-s * v)) = _
  simp_rw [← hp]
  rw [← integral_tsum_of_summable_integral_norm hFint hsum]
  simp_rw [hFi]
  rw [tsum_div_const, ← LSeries, hseries]
  simp [div_eq_mul_inv, mul_comm]

/-- The reciprocal Laplace denominator is uniformly bounded on any fixed
bounded part of the closed right half plane, with its pole factor removed.
The residue of zeta supplies the removable value at the origin. -/
theorem graham_zeta_laplace_compact_bound (R : ℝ) :
    ∃ C > 0, ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ‖(s * riemannZeta (1 + s))⁻¹‖ ≤ C := by
  classical
  let K : Set ℂ := Metric.closedBall 1 R ∩ {z | 1 ≤ z.re}
  let G := Function.update (fun z : ℂ ↦ (z - 1) * riemannZeta z) 1 1
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hG : Continuous G := continuous_iff_continuousAt.mpr fun z ↦ by
    rcases eq_or_ne z 1 with rfl | hz
    · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
    · apply (continuousAt_update_of_ne hz).2
      exact (continuousAt_id.sub continuousAt_const).mul
        (differentiableAt_riemannZeta hz).continuousAt
  have hG0 : ∀ z ∈ K, G z ≠ 0 := by
    intro z hz
    rcases eq_or_ne z 1 with rfl | hz1
    · simp [G]
    · dsimp only [G]
      rw [Function.update_of_ne hz1]
      exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_one_le_re hz.2)
  have hc : ContinuousOn (fun z : ℂ ↦ ‖(G z)⁻¹‖) K :=
    (hG.continuousOn.inv₀ hG0).norm
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro s hs hR
  have hs0 : s ≠ 0 := by
    intro h
    simp [h] at hs
  have hpos : 1 + s ≠ (1 : ℂ) := by simp [hs0]
  have hmem : 1 + s ∈ K := by
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hR
    · simpa using hs.le
  have h := hB (mem_image_of_mem (fun z ↦ ‖(G z)⁻¹‖) hmem)
  simpa [G, Function.update_of_ne hpos] using h.trans (le_max_right 1 B)

/-- The damped Möbius sum is integrable for every positive damping parameter. -/
theorem graham_damped_mobius_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (grahamDampedMobius ε) := by
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hzeta : riemannZeta (1 + (ε : ℂ)) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by simpa using hε.le)
  by_contra hn
  have h := graham_moebius_laplace (s := ε) (by simpa)
  change (∫ v, grahamDampedMobius ε v) = 1 / ((ε : ℂ) * riemannZeta (1 + (ε : ℂ))) at h
  rw [integral_undef hn] at h
  exact (div_ne_zero one_ne_zero (mul_ne_zero hεc hzeta)) h.symm

/-- In Mathlib's Fourier convention the imaginary part of the Laplace variable
is two pi times the frequency. -/
theorem graham_damped_mobius_fourier {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    𝓕 (grahamDampedMobius ε) t =
      1 / (((ε : ℂ) + (2 * Real.pi * t : ℝ) * Complex.I) *
        riemannZeta (1 + ((ε : ℂ) + (2 * Real.pi * t : ℝ) * Complex.I))) := by
  let s : ℂ := (ε : ℂ) + (2 * Real.pi * t : ℝ) * Complex.I
  have hs : 0 < s.re := by simpa [s] using hε
  change _ = 1 / (s * riemannZeta (1 + s))
  rw [← graham_moebius_laplace hs, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with v
  simp only [smul_eq_mul, grahamDampedMobius, grahamReciprocalMobius]
  rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
  congr 2
  dsimp [s]
  push_cast
  ring

/-- The damped sum is bounded pointwise. The harmonic estimate and the
elementary exponential inequality suffice for membership in L2. -/
theorem graham_damped_mobius_norm_le {ε : ℝ} (hε : 0 < ε) (v : ℝ) :
    ‖grahamDampedMobius ε v‖ ≤ 1 + ε⁻¹ := by
  by_cases hv : 0 ≤ v
  · have hb : ‖grahamReciprocalMobius (Real.exp v)‖ ≤ 1 + v := by
      calc
        _ ≤ ∑ n ∈ Finset.Ioc 0 ⌊Real.exp v⌋₊, (n : ℝ)⁻¹ := by
          unfold grahamReciprocalMobius
          refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
          have hcoef : ‖(μ n : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_intCast]
            exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) hcoef
        _ = harmonic ⌊Real.exp v⌋₊ := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          have hI (N : ℕ) : Finset.Ioc 0 N = Finset.Icc 1 N := by
            ext n
            simp only [Finset.mem_Ioc, Finset.mem_Icc]
            omega
          simp [hI]
        _ ≤ _ := by simpa using harmonic_floor_le_one_add_log _ (Real.one_le_exp_iff.mpr hv)
    rw [grahamDampedMobius, norm_mul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, neg_mul]
    apply (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    have hprod : 1 + v ≤ (1 + ε⁻¹) * (1 + ε * v) := by
      have hi : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
      calc
        1 + v ≤ 1 + v + ε⁻¹ + ε * v := by
          linarith [inv_nonneg.mpr hε.le, mul_nonneg hε.le hv]
        _ = _ := by linear_combination -v * hi
    exact hprod.trans (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (ε * v)) (by positivity))
  · have hf : ⌊Real.exp v⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr (lt_of_not_ge hv))
    simp [grahamDampedMobius, grahamReciprocalMobius, hf, show 0 ≤ 1 + ε⁻¹ by positivity]

end LeanLab.LPZ2007.SplitDensity837
