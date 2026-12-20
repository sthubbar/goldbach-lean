module

public import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129
public import LeanLab.Linnik1951.Burst1122LineShift
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
public import LeanLab.PNTPort.DirichletZF.ZeroFree

/-!
Knapowski 1962, page 172, displays 3.3 to 3.6.
The Fourier coefficient of the smoothed kernel has bounded support.
The right-line Dirichlet series reduces the contour integral to prime powers.
Source https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay36

open Complex MeasureTheory Set Filter Topology
open KnapowskiSec36Split1129 KnapowskiSplit1129

/-- Knapowski 1962, page 172. The removable hyperbolic sine quotient is bounded by the exponential of the absolute real part. -/
private theorem norm_dslope_sinh_le_exp (z : ℂ) :
    ‖dslope Complex.sinh 0 z‖ ≤ Real.exp |z.re| := by
  by_cases hz : z = 0
  · subst z
    simp [dslope_same, (Complex.hasDerivAt_sinh (0 : ℂ)).deriv]
  have he : dslope Complex.sinh 0 z =
      (2 : ℂ)⁻¹ * ∫ x : ℝ in (-1)..1, Complex.exp (z * (x : ℂ)) := by
    rw [dslope_of_ne _ hz, slope, sub_zero, Complex.sinh_zero, vsub_eq_sub, sub_zero,
      integral_exp_mul_complex hz, Complex.sinh]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_one, mul_neg, smul_eq_mul]
    ring
  rw [he, norm_mul, norm_inv, Complex.norm_ofNat]
  have hi : ‖∫ x : ℝ in (-1)..1, Complex.exp (z * (x : ℂ))‖ ≤
      Real.exp |z.re| * |(1 : ℝ) - (-1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_exp.mpr (calc
      z.re * x ≤ |z.re * x| := le_abs_self _
      _ = |z.re| * |x| := abs_mul _ _
      _ ≤ |z.re| := mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨hx.1.le, hx.2⟩))
  norm_num at hi ⊢
  linarith

/-- Knapowski 1962, page 172. Off the real axis the same bound also divides by the absolute imaginary part. -/
private theorem norm_dslope_sinh_le_exp_div (z : ℂ) (hz : z.im ≠ 0) :
    ‖dslope Complex.sinh 0 z‖ ≤ Real.exp |z.re| / |z.im| := by
  have hn : z ≠ 0 := fun h => hz (by simpa using congrArg Complex.im h)
  rw [dslope_of_ne _ hn, slope, sub_zero, Complex.sinh_zero, vsub_eq_sub, sub_zero,
    smul_eq_mul, norm_mul, norm_inv]
  have hs : ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat]
    calc
      ‖Complex.exp z - Complex.exp (-z)‖ / 2 ≤
          (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
      _ ≤ Real.exp |z.re| := by
        rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
        linarith [Real.exp_le_exp.mpr (le_abs_self z.re),
          Real.exp_le_exp.mpr (neg_le_abs z.re)]
  rw [div_eq_mul_inv, mul_comm (Real.exp _)]
  exact mul_le_mul (inv_anti₀ (abs_pos.mpr hz) (Complex.abs_im_le_norm z)) hs
    (norm_nonneg _) (by positivity)

/-- Knapowski 1962, page 172. For a power of at least two the kernel on any vertical line has an integrable Cauchy majorant. -/
private theorem norm_vertical_sinh_power_le (d : ℝ) (r : ℕ) (hr : 2 ≤ r) (z : ℂ) :
    ‖Complex.exp ((d : ℂ) * z) * dslope Complex.sinh 0 z ^ r‖ ≤
    (2 * Real.exp (d * z.re + r * |z.re|)) * (1 + z.im ^ 2)⁻¹ := by
  rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, norm_pow]
  have hp : Real.exp (r * |z.re|) = Real.exp |z.re| ^ r := Real.exp_nat_mul _ _
  rw [Real.exp_add, hp]
  have hbasic := pow_le_pow_left₀ (norm_nonneg _) (norm_dslope_sinh_le_exp z) r
  by_cases ht : |z.im| ≤ 1
  · have hsq : z.im ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z.im]
    calc
      Real.exp (d * z.re) * ‖dslope Complex.sinh 0 z‖ ^ r
          ≤ Real.exp (d * z.re) * Real.exp |z.re| ^ r :=
        mul_le_mul_of_nonneg_left hbasic (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith only [mul_nonneg (show 0 ≤ Real.exp (d * z.re) * Real.exp |z.re| ^ r by positivity)
          (sub_nonneg.mpr hsq)]
  · have ht' : 1 < |z.im| := lt_of_not_ge ht
    have hz : z.im ≠ 0 := by
      intro h
      simp [h] at ht'
      linarith
    have hdecay := pow_le_pow_left₀ (norm_nonneg _) (norm_dslope_sinh_le_exp_div z hz) r
    rw [div_pow] at hdecay
    have hp2 : |z.im| ^ 2 ≤ |z.im| ^ r := pow_le_pow_right₀ ht'.le hr
    have hsq : 1 ≤ z.im ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z.im]
    have hdecay' : ‖dslope Complex.sinh 0 z‖ ^ r ≤ Real.exp |z.re| ^ r / (z.im ^ 2) := by
      apply hdecay.trans
      rw [← sq_abs]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp2
    calc
      Real.exp (d * z.re) * ‖dslope Complex.sinh 0 z‖ ^ r
          ≤ Real.exp (d * z.re) * (Real.exp |z.re| ^ r / z.im ^ 2) :=
        mul_le_mul_of_nonneg_left hdecay' (by positivity)
      _ ≤ _ := by
        rw [← mul_div_assoc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_nonneg (show 0 ≤ Real.exp (d * z.re) * Real.exp |z.re| ^ r by positivity)
          (sub_nonneg.mpr hsq)]


private noncomputable def shiftedSinhPower (d : ℝ) (r : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((d : ℂ) * z) * dslope Complex.sinh 0 z ^ r

/-- Knapowski 1962, page 172. The normalized, exponentially shifted kernel is entire. -/
private theorem shiftedSinhPower_differentiable (d : ℝ) (r : ℕ) :
    Differentiable ℂ (shiftedSinhPower d r) := by
  have hd : Differentiable ℂ (dslope Complex.sinh (0 : ℂ)) := by
    rw [← differentiableOn_univ, Complex.differentiableOn_dslope (Filter.univ_mem : Set.univ ∈ 𝓝 (0 : ℂ)),
      differentiableOn_univ]
    exact Complex.differentiable_sinh
  have he : Differentiable ℂ (fun z : ℂ => Complex.exp ((d : ℂ) * z)) := by fun_prop
  exact he.mul (hd.pow r)

/-- Knapowski 1962, page 172. On every vertical line the shifted kernel is integrable. -/
private theorem shiftedSinhPower_integrable (d : ℝ) (r : ℕ) (hr : 2 ≤ r) (σ : ℝ) :
    Integrable fun t : ℝ => shiftedSinhPower d r ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  have hc : Continuous (fun t : ℝ => shiftedSinhPower d r ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    (shiftedSinhPower_differentiable d r).continuous.comp (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul (2 * Real.exp (d * σ + r * |σ|))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  simpa [shiftedSinhPower] using norm_vertical_sinh_power_le d r hr ((σ : ℂ) + t * Complex.I)

/-- Knapowski 1962, page 172. The norm of the line integral is bounded by the integrated Cauchy majorant. -/
private theorem shiftedSinhPower_integral_le (d : ℝ) (r : ℕ) (hr : 2 ≤ r) (σ : ℝ) :
    ‖∫ t : ℝ, shiftedSinhPower d r ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      2 * Real.pi * Real.exp (d * σ + r * |σ|) := by
  refine (norm_integral_le_of_norm_le
    (integrable_inv_one_add_sq.const_mul (2 * Real.exp (d * σ + r * |σ|)))
    (ae_of_all _ fun t => ?_)).trans_eq ?_
  · simpa [shiftedSinhPower] using norm_vertical_sinh_power_le d r hr ((σ : ℂ) + t * Complex.I)
  · rw [integral_const_mul, integral_univ_inv_one_add_sq]
    ring

/-- Knapowski 1962, page 172. The integral is independent of the abscissa of the vertical line. -/
private theorem shiftedSinhPower_shift (d : ℝ) (r : ℕ) (hr : 2 ≤ r) (a b : ℝ) (hab : a ≤ b) :
    (∫ t : ℝ, shiftedSinhPower d r ((a : ℂ) + (t : ℂ) * Complex.I)) =
    ∫ t : ℝ, shiftedSinhPower d r ((b : ℂ) + (t : ℂ) * Complex.I) := by
  let D := max |a| |b|
  let C := 2 * Real.exp (|d| * D + r * D)
  have hlim : Tendsto (fun u : ℝ => C * (1 + u ^ 2)⁻¹) atTop (𝓝 0) := by
    have hu : Tendsto (fun t : ℝ => 1 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide))
    simpa using (tendsto_inv_atTop_zero.comp hu).const_mul C
  refine LeanLab.Linnik1951.Task519.strip_shift_b1122x (shiftedSinhPower d r) a b hab
    (fun z _ _ => shiftedSinhPower_differentiable d r z)
    (shiftedSinhPower_integrable d r hr a) (shiftedSinhPower_integrable d r hr b)
    _ hlim ?_
  intro z ha hb
  have hD : |z.re| ≤ D := abs_le.mpr
    ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans ha),
      hb.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have h1 : d * z.re ≤ |d| * D := by
    calc d * z.re ≤ |d * z.re| := le_abs_self _
      _ = |d| * |z.re| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
  have h2 : (r : ℝ) * |z.re| ≤ r * D := mul_le_mul_of_nonneg_left hD (by positivity)
  have hbound := norm_vertical_sinh_power_le d r hr z
  refine hbound.trans ?_
  rw [sq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add h1 h2)) (by norm_num))
    (by positivity)

/-- Knapowski 1962, page 172. When the absolute shift exceeds the smoothing power, the line integral vanishes. -/
private theorem shiftedSinhPower_integral_zero (d : ℝ) (r : ℕ) (hr : 2 ≤ r) (hd : (r : ℝ) < |d|) :
    (∫ t : ℝ, shiftedSinhPower d r ((t : ℂ) * Complex.I)) = 0 := by
  let V : ℝ → ℂ := fun σ => ∫ t : ℝ, shiftedSinhPower d r ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hV (σ : ℝ) : V σ = V 0 := by
    rcases le_total σ 0 with hσ | hσ
    · exact shiftedSinhPower_shift d r hr σ 0 hσ
    · exact (shiftedSinhPower_shift d r hr 0 σ hσ).symm
  have hnonpos : ‖V 0‖ ≤ 0 := by
    rcases le_or_gt 0 d with h | h
    · rw [abs_of_nonneg h] at hd
      have he : Tendsto (fun u : ℝ => 2 * Real.pi * Real.exp ((r - d) * u)) atTop (𝓝 0) := by
        have hcoef : 0 < d - (r : ℝ) := sub_pos.mpr hd
        have harg : Tendsto (fun u : ℝ => (r - d) * u) atTop atBot := by
          convert tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hcoef) using 1
          ext u
          simp only [Function.comp_apply, id_eq]
          ring
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * Real.pi)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds he ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have hb := shiftedSinhPower_integral_le d r hr (-u)
      change ‖V (-u)‖ ≤ _ at hb
      rw [hV, abs_neg, abs_of_nonneg hu] at hb
      convert hb using 3
      ring
    · rw [abs_of_neg h] at hd
      have he : Tendsto (fun u : ℝ => 2 * Real.pi * Real.exp ((d + r) * u)) atTop (𝓝 0) := by
        have hcoef : 0 < -(d + (r : ℝ)) := by linarith
        have harg : Tendsto (fun u : ℝ => (d + r) * u) atTop atBot := by
          convert tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hcoef) using 1
          ext u
          simp only [Function.comp_apply, id_eq]
          ring
        simpa using (Real.tendsto_exp_atBot.comp harg).const_mul (2 * Real.pi)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds he ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
      have hb := shiftedSinhPower_integral_le d r hr u
      change ‖V u‖ ≤ _ at hb
      rw [hV, abs_of_nonneg hu] at hb
      convert hb using 3
      ring
  simpa [V] using norm_le_zero_iff.mp hnonpos

/-- The normalized hyperbolic-sine kernel in Knapowski, page 172. -/
private noncomputable def verticalKernel (A B u : ℝ) (r : ℕ) (t : ℝ) : ℂ :=
  (Complex.exp ((A : ℂ) * (2 + t * Complex.I)) *
    ((Complex.exp ((B : ℂ) * (2 + t * Complex.I)) -
      Complex.exp (-((B : ℂ) * (2 + t * Complex.I)))) /
      (2 * (B : ℂ) * (2 + t * Complex.I)))) ^ r *
    Complex.exp (-(u : ℂ) * (2 + t * Complex.I))

/-- Knapowski 1962, page 172. Changing the vertical variable by the smoothing scale gives the normalized kernel. -/
private theorem verticalKernel_eq (A B u : ℝ) (hB : 0 < B) (r : ℕ) (t : ℝ) :
    verticalKernel A B u r t =
      shiftedSinhPower ((A * r - u) / B) r ((2 * B : ℝ) + (B * t : ℝ) * Complex.I) := by
  let w : ℂ := 2 + t * Complex.I
  have hw : w ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [w] at he
  have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hBw : (B : ℂ) * w ≠ 0 := mul_ne_zero hBc hw
  have he : ((2 * B : ℝ) : ℂ) + ((B * t : ℝ) : ℂ) * Complex.I = (B : ℂ) * w := by
    push_cast
    dsimp [w]
    ring
  unfold verticalKernel shiftedSinhPower
  rw [he, dslope_of_ne _ hBw, slope, sub_zero, Complex.sinh_zero, vsub_eq_sub, sub_zero,
    smul_eq_mul, Complex.sinh]
  change (Complex.exp ((A : ℂ) * w) *
    ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) /
      (2 * (B : ℂ) * w))) ^ r * Complex.exp (-(u : ℂ) * w) = _
  have he1 : (Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) /
      (2 * (B : ℂ) * w) = ((B : ℂ) * w)⁻¹ *
        ((Complex.exp ((B : ℂ) * w) - Complex.exp (-((B : ℂ) * w))) / 2) := by
    field_simp
  rw [he1, mul_pow, ← Complex.exp_nat_mul]
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp
  ring

/-- LEAF. Class MEDIUM. Knapowski 1962, page 172, displays 3.3 to 3.5.
The coefficient kernel is at most one over B in norm and vanishes
outside the stated logarithmic window. -/
private theorem verticalKernel_bound_and_support (A B u : ℝ) (hB : 0 < B) (r : ℕ) (hr : 2 ≤ r) :
    Integrable (verticalKernel A B u r) ∧
    ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, verticalKernel A B u r t‖ ≤ 1 / B ∧
    (u < (A - B) * r ∨ (A + B) * r < u →
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t, verticalKernel A B u r t = 0) := by
  let d := (A * r - u) / B
  let g : ℝ → ℂ := fun t => shiftedSinhPower d r ((2 * B : ℝ) + (t : ℂ) * Complex.I)
  have he : verticalKernel A B u r = fun t : ℝ => g (B * t) := by
    funext t
    exact verticalKernel_eq A B u hB r t
  have hs := shiftedSinhPower_shift d r hr 0 (2 * B) (by positivity)
  have hi := shiftedSinhPower_integrable d r hr (2 * B)
  refine ⟨he ▸ hi.comp_mul_left' hB.ne', ?_, ?_⟩
  · have h0 := shiftedSinhPower_integral_le d r hr 0
    simp only [Complex.ofReal_zero, abs_zero, mul_zero, add_zero, Real.exp_zero, mul_one] at h0
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), he,
      Measure.integral_comp_mul_left, norm_smul, Real.norm_eq_abs]
    simp only [abs_abs, abs_inv, abs_of_pos hB]
    change (2 * Real.pi)⁻¹ * (B⁻¹ * ‖∫ t : ℝ, g t‖) ≤ _
    have hle : ‖∫ t : ℝ, g t‖ ≤ 2 * Real.pi := by
      rw [show (∫ t : ℝ, g t) = _ from hs.symm]
      simpa using h0
    calc _ ≤ (2 * Real.pi)⁻¹ * (B⁻¹ * (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by positivity)) (by positivity)
      _ = 1 / B := by
        field_simp
  · intro hu
    have hd : (r : ℝ) < |d| := by
      rcases hu with hu | hu
      · have h : (r : ℝ) < d := by
          apply (lt_div_iff₀ hB).2
          linarith
        exact h.trans_le (le_abs_self _)
      · have h : (r : ℝ) < -d := by
          rw [show -d = (u - A * r) / B by dsimp [d]; ring]
          apply (lt_div_iff₀ hB).2
          linarith
        exact h.trans_le (neg_le_abs _)
    have hz := shiftedSinhPower_integral_zero d r hr hd
    rw [he, Measure.integral_comp_mul_left]
    change _ * (_ • ∫ t, g t) = _
    rw [show (∫ t, g t) = _ from hs.symm]
    simp [hz]

open Complex DirichletCharacter MeasureTheory
open scoped LSeries.notation ArithmeticFunction.vonMangoldt

private noncomputable def productCoefficient {m : ℕ}
    (χ₁ χ : DirichletCharacter ℂ m) (gap : ℝ) (n : ℕ) : ℂ :=
  (ArithmeticFunction.vonMangoldt n : ℂ) * χ n *
    (1 + χ₁ n / (n : ℂ) ^ (gap : ℂ))

/-- Knapowski 1962, page 172. The coefficient of the logarithmic derivative of the product is the sum of the two twisted Dirichlet coefficients. -/
private theorem productCoefficient_term {m : ℕ}
    (χ₁ χ : DirichletCharacter ℂ m) (gap : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (productCoefficient χ₁ χ gap) s n =
      LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s n +
      LSeries.term (↗(χ * χ₁) * ↗ArithmeticFunction.vonMangoldt) (s + (gap : ℂ)) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [LSeries.term_of_ne_zero hn, Pi.mul_apply, productCoefficient,
    MulChar.mul_apply, Complex.cpow_add _ _ hc]
  ring

/-- Knapowski 1962, page 172. The coefficients of this product series are summable to the right of one. -/
private theorem productCoefficient_summable {m : ℕ}
    (χ₁ χ : DirichletCharacter ℂ m) (gap : ℝ) (hgap : 0 ≤ gap) (s : ℂ) (hs : 1 < s.re) :
    Summable (LSeries.term (productCoefficient χ₁ χ gap) s) := by
  have hs' : 1 < (s + (gap : ℂ)).re := by simp; linarith
  have ha : Summable (LSeries.term (↗χ * ↗ArithmeticFunction.vonMangoldt) s) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
  have hb : Summable (LSeries.term (↗(χ * χ₁) * ↗ArithmeticFunction.vonMangoldt) (s + (gap : ℂ))) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ * χ₁) hs'
  exact (ha.add hb).congr (fun n => (productCoefficient_term χ₁ χ gap s n).symm)

/-- Knapowski 1962, page 172. The negative logarithmic derivative equals the product coefficient Dirichlet series to the right of one. -/
private theorem product_neg_logDeriv {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (gap : ℝ) (hgap : 0 ≤ gap) (s : ℂ) (hs : 1 < s.re) :
    -logDeriv (fun z : ℂ => χ.LFunction z * (χ * χ₁).LFunction (z + (gap : ℂ))) s =
      LSeries (productCoefficient χ₁ χ gap) s := by
  have hs' : 1 < (s + (gap : ℂ)).re := by simp; linarith
  have hn (z : ℂ) (hz : 1 < z.re) : z ≠ 1 := by
    intro h
    simp [h] at hz
  have h₁ := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ)
    (Or.inr (hn s hs)) hs.le
  have h₂ := DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ * χ₁)
    (Or.inr (hn _ hs')) hs'.le
  have hd₁ := χ.differentiableAt_LFunction s (Or.inl (hn s hs))
  have hd₂ : DifferentiableAt ℂ (fun z : ℂ => (χ * χ₁).LFunction (z + (gap : ℂ))) s :=
    ((χ * χ₁).differentiableAt_LFunction (s + (gap : ℂ)) (Or.inl (hn _ hs'))).comp s (by fun_prop)
  change -logDeriv (χ.LFunction * fun z : ℂ => (χ * χ₁).LFunction (z + (gap : ℂ))) s = _
  rw [logDeriv_mul s h₁ h₂ hd₁ hd₂, neg_add]
  simp only [logDeriv_apply, ← neg_div, deriv_comp_add_const]
  rw [LeanLab.PNTPort.DirichletZF.neg_logDeriv_eq_LSeries χ hs,
    LeanLab.PNTPort.DirichletZF.neg_logDeriv_eq_LSeries (χ * χ₁) hs']
  unfold LSeries
  rw [← (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs).tsum_add
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ * χ₁) hs')]
  exact tsum_congr (fun n => (productCoefficient_term χ₁ χ gap s n).symm)

/-- Knapowski 1962, page 172. The norm of a product coefficient term is bounded by the logarithm times the real quadratic factor times the reciprocal power. -/
private theorem productCoefficient_term_norm {m : ℕ} (χ₁ χ : DirichletCharacter ℂ m)
    (hq : χ₁ * χ₁ = 1) (gap : ℝ) (hgap : 0 ≤ gap) (s : ℂ) {n : ℕ} (hn : 2 ≤ n) :
    ‖LSeries.term (productCoefficient χ₁ χ gap) s n‖ ≤
      Real.log n * (1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) * (n : ℝ) ^ (-s.re) := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hreal : ((χ₁ n).re : ℂ) = χ₁ n := by
    have hq' : MulChar.IsQuadratic χ₁ :=
      MulChar.isQuadratic_iff_sq_eq_one.mpr (by simpa [pow_two] using hq)
    rcases hq' (n : ZMod m) with h | h | h <;> simp [h]
  have hrealnorm : |(χ₁ n).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ₁.norm_le_one _)
  have hpow : (n : ℝ) ^ (-gap) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
  have hweight : 0 ≤ 1 + (χ₁ n).re * (n : ℝ) ^ (-gap) := by
    have hlo := (abs_le.mp hrealnorm).1
    have h := mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hnpos.le (-gap))
    linarith
  rw [LSeries.norm_term_eq, ite_eq_right hn0, productCoefficient, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have he : 1 + χ₁ n / (n : ℂ) ^ (gap : ℂ) =
      ((1 + (χ₁ n).re * (n : ℝ) ^ (-gap) : ℝ) : ℂ) := by
    conv_lhs => rw [← hreal]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hnpos.le]
    push_cast
    rw [Real.rpow_neg hnpos.le, div_eq_mul_inv]
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hweight]
  rw [Real.rpow_neg hnpos.le s.re, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ hweight
  exact (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)).trans
    ArithmeticFunction.vonMangoldt_le_log

/-- Knapowski 1962, page 172. The logarithmic and reciprocal weights are bounded by the exponential factor at the upper endpoint. -/
private theorem knapowski_scalar_bound (X alpha b gap : ℝ) (hX : 1 ≤ X) (ha : 0 < alpha)
    (hb : 0 ≤ b) (hg : 0 < gap) {n : ℕ} (hn : 2 ≤ n)
    (hupper : (n : ℝ) ≤ X ^ (3 * alpha * b)) :
    Real.log n * (n : ℝ) ^ (-(1 - gap)) * (1 / (alpha / gap)) ≤
      (3 * b * Real.exp ((3 * alpha * b + 1) * (gap * Real.log X))) / n := by
  have hXpos : 0 < X := by linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog := Real.log_le_log hnpos hupper
  rw [Real.log_rpow hXpos] at hlog
  have hnlog := Real.log_nonneg hn₁
  have hlam : 0 ≤ gap * Real.log X := mul_nonneg hg.le (Real.log_nonneg hX)
  have hpow : (n : ℝ) ^ gap ≤ Real.exp (3 * alpha * b * (gap * Real.log X)) := by
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlog hg.le]
  have hcoef : Real.log n * (gap / alpha) ≤ 3 * b * (gap * Real.log X) := by
    have hx := mul_le_mul_of_nonneg_right hlog (div_nonneg hg.le ha.le)
    apply hx.trans_eq
    field_simp
  have hlamexp := Real.add_one_le_exp (gap * Real.log X)
  rw [show -(1 - gap) = gap + (-1 : ℝ) by ring, Real.rpow_add hnpos,
    Real.rpow_neg_one, one_div_div]
  calc
    _ = (Real.log n * (gap / alpha)) * (n : ℝ) ^ gap * (n : ℝ)⁻¹ := by ring
    _ ≤ (3 * b * (gap * Real.log X)) *
        Real.exp (3 * alpha * b * (gap * Real.log X)) * (n : ℝ)⁻¹ := by gcongr
    _ ≤ (3 * b * Real.exp (gap * Real.log X)) *
        Real.exp (3 * alpha * b * (gap * Real.log X)) * (n : ℝ)⁻¹ := by
      gcongr
      linarith
    _ = _ := by
      rw [show (3 * alpha * b + 1) * (gap * Real.log X) =
        gap * Real.log X + 3 * alpha * b * (gap * Real.log X) by ring, Real.exp_add]
      ring

/-- Knapowski 1962, page 172. Each term on the vertical line factors into its value at the selected zero and its oscillating logarithmic exponential. -/
private theorem term_kernel_factor (a : ℕ → ℂ) (ρ w : ℂ) (n : ℕ) :
    LSeries.term a (ρ + w) n =
      LSeries.term a ρ n * Complex.exp (-(Real.log n : ℂ) * w) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnr : (0 : ℝ) ≤ n := by positivity
  simp only [LSeries.term_of_ne_zero hn]
  rw [Complex.cpow_add _ _ hnc]
  have he : Complex.exp (-(Real.log n : ℂ) * w) = ((n : ℂ) ^ w)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hnc, ← Complex.exp_neg, ← Complex.ofReal_natCast,
      Complex.ofReal_log hnr]
    congr 1
    ring
  rw [he]
  ring

/-- Knapowski 1962, page 172. Integration can pass through the absolutely summable right-line series and leaves the coefficient kernel termwise. -/
private theorem kernel_times_logDeriv_expansion {m : ℕ} [NeZero m]
    (χ₁ χ : DirichletCharacter ℂ m) (gap A B : ℝ) (hgap : 0 ≤ gap) (hB : 0 < B)
    (ρ : ℂ) (hρ : 1 / 2 ≤ ρ.re) (r : ℕ) (hr : 2 ≤ r) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ t : ℝ, verticalKernel A B 0 r t *
        (-logDeriv (fun z : ℂ => χ.LFunction z * (χ * χ₁).LFunction (z + (gap : ℂ)))
          (ρ + (2 + (t : ℂ) * Complex.I)))) =
      ∑' n : ℕ, LSeries.term (productCoefficient χ₁ χ gap) ρ n *
        (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, verticalKernel A B (Real.log n) r t) := by
  let a := productCoefficient χ₁ χ gap
  let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
  let H : ℝ → ℂ := verticalKernel A B 0 r
  let G : ℕ → ℝ → ℂ := fun n t => H t * LSeries.term a (ρ + w t) n
  have hH : Integrable H := (verticalKernel_bound_and_support A B 0 hB r hr).1
  have hright (t : ℝ) : 1 < (ρ + w t).re := by norm_num [w]; linarith
  have hsum : Summable (LSeries.term a (ρ + w 0)) :=
    productCoefficient_summable χ₁ χ gap hgap _ (hright 0)
  have hGnorm (n : ℕ) (t : ℝ) :
      ‖G n t‖ = ‖LSeries.term a (ρ + w 0) n‖ * ‖H t‖ := by
    have hw : (ρ + w t).re = (ρ + w 0).re := by norm_num [w]
    rw [show G n t = H t * LSeries.term a (ρ + w t) n from rfl, norm_mul,
      LSeries.norm_term_eq, LSeries.norm_term_eq, hw, mul_comm]
  have hg (n : ℕ) (t : ℝ) : G n t = LSeries.term a ρ n *
      verticalKernel A B (Real.log n) r t := by
    dsimp [G]
    rw [term_kernel_factor]
    simp only [H, w, verticalKernel, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one]
    ring
  have hgi (n : ℕ) : Integrable (G n) := by
    rw [show G n = _ from funext (hg n)]
    exact (verticalKernel_bound_and_support A B (Real.log n) hB r hr).1.const_mul _
  have hi (n : ℕ) :
      (∫ t : ℝ, ‖G n t‖) = ‖LSeries.term a (ρ + w 0) n‖ * ∫ t : ℝ, ‖H t‖ := by
    simp_rw [hGnorm]
    exact integral_const_mul _ _
  have hgs : Summable (fun n : ℕ => ∫ t : ℝ, ‖G n t‖) := by
    simp_rw [hi]
    exact hsum.norm.mul_right _
  have he (t : ℝ) :
      H t * (-logDeriv (fun z : ℂ => χ.LFunction z * (χ * χ₁).LFunction (z + (gap : ℂ)))
          (ρ + w t)) = ∑' n : ℕ, G n t := by
    rw [product_neg_logDeriv χ₁ χ gap hgap _ (hright t)]
    exact tsum_mul_left.symm
  change ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
    (∫ t, H t * (-logDeriv (fun z : ℂ => χ.LFunction z *
      (χ * χ₁).LFunction (z + (gap : ℂ))) (ρ + w t))) = _
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hgi hgs, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show G n = _ from funext (hg n), integral_const_mul]
  ring

open Finset

/-- LEAF. Class MEDIUM. Knapowski 1962, page 172, display 3.6.
Only prime powers in the smoothed interval contribute to the line integral. -/
private theorem display36_bound (a b alpha : ℝ) (ha : 0 < a) (hab : a ≤ b) (halpha : 1 < alpha)
    (m : ℕ) [NeZero m] (χ₁ χ : DirichletCharacter ℂ m) (β₁ : ℝ)
    (hβ₁ : β₁ < 1) (hq : χ₁ * χ₁ = 1)
    (ρ : ℂ) (hρlo : 1 / 2 ≤ ρ.re) (hρhi : ρ.re < 1)
    (r : ℕ) (hr : 2 ≤ r)
    (hlo : a * ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|))) ≤ r)
    (hhi : (r : ℝ) ≤ b * ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)))) :
    ‖((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ t : ℝ, verticalKernel (2 * alpha / (1 - ρ.re)) (alpha / (1 - ρ.re)) 0 r t *
        (-logDeriv (fun z : ℂ => χ.LFunction z *
          (χ * χ₁).LFunction (z + ((1 - β₁ : ℝ) : ℂ))) (ρ + (2 + t * Complex.I))))‖ ≤
      3 * b * Real.exp ((3 * alpha * b + 1) * ((1 - ρ.re) * Real.log (m * (1 + |ρ.im|)))) *
      ∑ n ∈ (Finset.Icc ⌈(m * (1 + |ρ.im|)) ^ (alpha * a)⌉₊
          ⌊(m * (1 + |ρ.im|)) ^ (3 * alpha * b)⌋₊).filter IsPrimePow,
        (1 + (χ₁ n).re * (n : ℝ) ^ (-(1 - β₁))) / (n : ℝ) := by
  let X : ℝ := m * (1 + |ρ.im|)
  let A : ℝ := 2 * alpha / (1 - ρ.re)
  let B : ℝ := alpha / (1 - ρ.re)
  let gap : ℝ := 1 - β₁
  let coeff := productCoefficient χ₁ χ gap
  let kernel (n : ℕ) : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ t : ℝ, verticalKernel A B (Real.log n) r t
  let T := (Finset.Icc ⌈X ^ (alpha * a)⌉₊ ⌊X ^ (3 * alpha * b)⌋₊).filter IsPrimePow
  let C := 3 * b * Real.exp ((3 * alpha * b + 1) * ((1 - ρ.re) * Real.log X))
  have hB : 0 < B := by dsimp [B]; positivity
  have hgap : 0 ≤ gap := by dsimp [gap]; linarith
  have hb : 0 ≤ b := ha.le.trans hab
  have hX : 1 ≤ X := by
    have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
    exact one_le_mul_of_one_le_of_one_le hm (by linarith [abs_nonneg ρ.im])
  have hXpos : 0 < X := by linarith
  have hlowexp : alpha * a * Real.log X ≤ (A - B) * r := by
    have h := mul_le_mul_of_nonneg_left hlo hB.le
    change B * (a * ((1 - ρ.re) * Real.log X)) ≤ B * r at h
    have e1 : A - B = B := by dsimp [A,B]; ring
    have e2 : B * (a * ((1 - ρ.re) * Real.log X)) = alpha * a * Real.log X := by
      have hne : 1 - ρ.re ≠ 0 := by linarith
      dsimp [B]
      field_simp
    simpa only [e1,e2,mul_comm B] using h
  have hupexp : (A + B) * r ≤ 3 * alpha * b * Real.log X := by
    have h := mul_le_mul_of_nonneg_left hhi (show 0 ≤ 3 * B by positivity)
    change 3 * B * r ≤ 3 * B * (b * ((1 - ρ.re) * Real.log X)) at h
    have e1 : A + B = 3 * B := by dsimp [A,B]; ring
    have e2 : 3 * B * (b * ((1 - ρ.re) * Real.log X)) = 3 * alpha * b * Real.log X := by
      have hne : 1 - ρ.re ≠ 0 := by linarith
      dsimp [B]
      field_simp
    simpa only [e1,e2] using h
  have hsupport (n : ℕ) (hn : n ∉ T) :
      LSeries.term coeff ρ n * kernel n = 0 := by
    by_cases hp : IsPrimePow n
    · have hnpos : (0 : ℝ) < n := by exact_mod_cast hp.one_lt.trans' Nat.zero_lt_one
      have hbounds : (n : ℝ) < X ^ (alpha * a) ∨ X ^ (3 * alpha * b) < (n : ℝ) := by
        by_contra! h
        exact hn (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h.1,
            Nat.le_floor h.2⟩, hp⟩)
      apply mul_eq_zero.mpr
      right
      apply (verticalKernel_bound_and_support A B (Real.log n) hB r hr).2.2
      rcases hbounds with h | h
      · left
        have hlog := Real.log_lt_log hnpos h
        rw [Real.log_rpow hXpos] at hlog
        exact hlog.trans_le hlowexp
      · right
        have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hXpos _) h
        rw [Real.log_rpow hXpos] at hlog
        exact hupexp.trans_lt hlog
    · have hnΛ := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hp
      have hc : coeff n = 0 := by simp [coeff, productCoefficient, hnΛ]
      by_cases hz : n = 0
      · simp [hz]
      · simp [LSeries.term_of_ne_zero hz, hc]
  rw [kernel_times_logDeriv_expansion χ₁ χ gap A B hgap hB ρ hρlo r hr]
  change ‖∑' n, LSeries.term coeff ρ n * kernel n‖ ≤
    C * ∑ n ∈ T, (1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) / (n : ℝ)
  rw [tsum_eq_sum hsupport]
  calc
    _ ≤ ∑ n ∈ T, ‖LSeries.term coeff ρ n * kernel n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ T, C * ((1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_filter.mp hn
      have hn2 : 2 ≤ n := hn'.2.one_lt
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn'.2.one_lt.le
      have hnpos : (0 : ℝ) < n := by linarith
      have hNmax : (n : ℝ) ≤ X ^ (3 * alpha * b) := by
        have hf : (n : ℝ) ≤ (⌊X ^ (3 * alpha * b)⌋₊ : ℕ) := by
          exact_mod_cast (Finset.mem_Icc.mp hn'.1).2
        exact hf.trans (Nat.floor_le (by positivity))
      have hpart : 0 ≤ 1 + (χ₁ n).re * (n : ℝ) ^ (-gap) := by
        have hchi := abs_le.mp ((Complex.abs_re_le_norm _).trans (χ₁.norm_le_one n))
        have hpow := Real.rpow_le_one_of_one_le_of_nonpos hnR (neg_nonpos.mpr hgap)
        nlinarith [mul_le_mul_of_nonneg_right hchi.1 (Real.rpow_nonneg hnpos.le (-gap))]
      have h1 := productCoefficient_term_norm χ₁ χ hq gap hgap ρ hn2
      have h2 := (verticalKernel_bound_and_support A B (Real.log n) hB r hr).2.1
      have h3 := knapowski_scalar_bound X alpha b (1 - ρ.re) hX (by linarith) hb (by linarith) hn2 hNmax
      rw [show 1 - (1 - ρ.re) = ρ.re by ring] at h3
      rw [norm_mul]
      calc
        _ ≤ (Real.log n * (1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) * (n : ℝ) ^ (-ρ.re)) *
            (1 / B) := mul_le_mul h1 h2 (by positivity)
              (mul_nonneg (mul_nonneg (Real.log_nonneg hnR) hpart) (by positivity))
        _ = (Real.log n * (n : ℝ) ^ (-ρ.re) * (1 / B)) *
            (1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) := by ring
        _ ≤ (C / n) * (1 + (χ₁ n).re * (n : ℝ) ^ (-gap)) :=
          mul_le_mul_of_nonneg_right h3 hpart
        _ = _ := by ring
    _ = _ := (Finset.mul_sum ..).symm


/-- LEAF. Class MEDIUM. Knapowski 1962, page 172, displays 3.3 to 3.6.
The smoothed integral has the bound by the prime-power sum used in section 6. -/
theorem knapowski_display36_proved :
    leaf_knapowski_display36_1129_statement := by
  intro a b alpha ha hab halpha m hm χ₁ χ β₁ hβ₁ hq _ ρ hρlo hρhi r hr hlo hhi
  let : NeZero m := hm
  have hf : fKnap1129 χ₁ χ (1 - β₁) = fun z : ℂ =>
      χ.LFunction z * (χ * χ₁).LFunction (z + ((1 - β₁ : ℝ) : ℂ)) := rfl
  simpa [JrKnap1129, hf, lamKnap1129, primePowSum1129, kerKnap1129, verticalKernel,
    mul_neg, integral_neg, neg_mul] using
    display36_bound a b alpha ha hab halpha m χ₁ χ β₁ hβ₁ hq ρ hρlo hρhi r hr hlo hhi

end LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay36
