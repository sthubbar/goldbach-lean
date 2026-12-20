module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

/-!
P0069 page 22 Lemma 8, Rademacher reference 28.
Independent split of the ordinary Gamma quotient comparison.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.BHP1997.Decomp560a
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology

/-- Euler's integral bounds the complex Gamma function in the positive half plane.
Auxiliary estimate for Rademacher page 197 display 5.1. -/
theorem norm_Gamma_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖(Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1)‖ = _
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- Compact real Gamma bounds give a height-independent upper bound on positive strips.
Auxiliary estimate for Rademacher page 197 display 5.1. -/
theorem Gamma_bounded_on_positive_strip {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    apply ContinuousOn.mono Real.differentiableOn_Gamma_Ioi.continuousOn
    intro x hx
    exact ha.trans_le hx.1
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc
  refine ⟨Real.Gamma x, Real.Gamma_pos_of_pos (ha.trans_le hx.1), ?_⟩
  intro z hza hzb
  exact (norm_Gamma_le_real (ha.trans_le hza)).trans (hmax ⟨hza, hzb⟩)

/-- The exponential formula bounds the complex sine by exponential imaginary height.
Auxiliary estimate for the Gamma reflection formula used in page 197 display 5.1. -/
theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  have h1 : ‖Complex.exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using le_abs_self z.im
  have h2 : ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using neg_le_abs z.im
  have hh := (norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))).trans
    (add_le_add h1 h2)
  norm_num
  simp only [neg_mul] at hh
  linarith

/-- Away from the real axis, each positive integer shift can only increase the Gamma norm.
Auxiliary recurrence estimate for Rademacher page 197 display 5.1. -/
theorem Gamma_norm_le_nat_shift {z : ℂ} (ht : 1 ≤ |z.im|) (n : ℕ) :
    ‖Complex.Gamma z‖ ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 1 ≤ ‖z + n‖ := by
      have hh := Complex.abs_im_le_norm (z + n)
      simp only [add_im, natCast_im, add_zero] at hh
      exact ht.trans hh
    have hne : z + n ≠ 0 := by
      intro he
      rw [he, norm_zero] at hn
      norm_num at hn
    calc
      _ ≤ ‖Complex.Gamma (z + n)‖ := ih
      _ ≤ ‖z + n‖ * ‖Complex.Gamma (z + n)‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hn
      _ = ‖Complex.Gamma (z + (n + 1 : ℕ))‖ := by
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul]

/-- Gamma reflection expresses its reciprocal through a positive-height reflected Gamma value.
Source DLMF 5.5.3, auxiliary to Rademacher page 197 display 5.1. -/
theorem reciprocal_Gamma_reflection {z : ℂ} (ht : 1 ≤ |z.im|) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
  have him : z.im ≠ 0 := by intro he; norm_num [he] at ht
  have hΓ : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (by
    intro n he
    apply him
    have hh := congrArg Complex.im he
    simpa using hh)
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k he
    have hh := congrArg Complex.im he
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, intCast_im, intCast_re,
      mul_zero] at hh
    exact him ((mul_eq_zero.mp hh).resolve_left Real.pi_ne_zero)
  have hp : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z)) = Real.pi := by
    rw [← mul_assoc, Complex.Gamma_mul_Gamma_one_sub, div_mul_cancel₀ _ hsin]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).mpr
  calc
    _ = (Complex.Gamma z)⁻¹ *
        (Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z))) := by rw [hp]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hΓ, one_mul]

/-- Recurrence and reflection bound reciprocal Gamma at large height on each fixed strip.
Source DLMF 5.5.1 and 5.5.3, auxiliary to Rademacher page 197 display 5.1. -/
theorem reciprocal_Gamma_high_strip {a b : ℝ} (hab : a ≤ b) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → 1 ≤ |z.im| →
      ‖(Complex.Gamma z)⁻¹‖ ≤ A * Real.exp (Real.pi * |z.im|) := by
  obtain ⟨n, hn⟩ := exists_nat_gt b
  obtain ⟨C, hC, hupper⟩ := Gamma_bounded_on_positive_strip
    (a := 1 - b + n) (b := 1 - a + n) (by linarith) (by linarith)
  refine ⟨C / Real.pi, by positivity, ?_⟩
  intro z hza hzb ht
  have href : ‖Complex.Gamma (1 - z)‖ ≤ C := by
    refine (Gamma_norm_le_nat_shift (z := 1 - z) (by simpa using ht) n).trans ?_
    apply hupper <;> simp <;> linarith
  have hsin : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    simpa [abs_mul, Real.pi_pos.le] using norm_sin_le_exp_abs_im (Real.pi * z)
  rw [reciprocal_Gamma_reflection ht, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc
    _ ≤ (C * Real.exp (Real.pi * |z.im|)) / Real.pi := by
      gcongr
    _ = _ := by ring

end LeanLab.BHP1997.Decomp560a
