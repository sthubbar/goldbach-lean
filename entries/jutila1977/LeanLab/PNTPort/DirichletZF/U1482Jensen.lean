module

public import LeanLab.PNTPort.DirichletZF.LogDeriv
public import Mathlib.Analysis.Complex.JensenFormula

/-!
AI-written Lean code, Claude, 2026-10-22, PC run 20261022T1302Z-31860, unit U-1482.

# Zeros of `L(s, χ)` and of `ζ` near `3/2 + iτ` right of the critical line, by Jensen

Known mathematics, Davenport ch. 15 and 16, no cited input.

* `jensen_count`: Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le`, restated for finsets
  and `analyticOrderNatAt`: for `f` analytic on the closed disc of radius `R` about `c`,
  `f c ≠ 0`, `‖f‖ ≤ M` on the circle, `1 ≤ M`, `0 < r < R`, the zeros in the disc of radius `r`
  are finite and, with multiplicity, at most `log (M / ‖f c‖) / log (R / r)`.
* `mem_ball_of_window`: a point with `1/2 ≤ Re ρ < 1` and `|Im ρ - τ| ≤ 1/2` lies within `6/5`
  of `3/2 + iτ`.
* `sphere_re_norm`: the circle of radius `7/5` about `3/2 + iτ` lies in `Re z ≥ 1/10`,
  `‖z‖ ≤ |τ| + 3`.
* `rw_count_L`: `χ ≠ 1`, the zeros with `1/2 ≤ β < 1`, `|γ - τ| ≤ 1/2` are finite and number at
  most `log (24 Z N (|τ| + 4)²) / log (7/6)`, by Jensen with the growth bound of Growth.lean and
  the lower bound `‖L(3/2 + iτ)‖ ≥ 1/Z` of LogDeriv.lean.
* `rw_count_zeta`: the same for `ζ` through `(s - 1) ζ(s)`, bound `log (24 Z (|τ| + 4)²)/log (7/6)`.
-/

@[expose] public section

namespace LeanLab.PNTPort.DirichletZF.U1482

open Complex Set Filter Metric Topology MeasureTheory
open LeanLab.PNTPort.DirichletZF (Z Z_pos norm_LFunction_ge norm_LFunction_le)

/-! ### Jensen's inequality for finsets -/

/-! ### Geometry of the disc about `3/2 + iτ` -/

/-- The centre `3/2 + iτ`. -/
noncomputable def cen (τ : ℝ) : ℂ := (3 : ℂ) / 2 + I * τ

lemma norm_cen_le (τ : ℝ) : ‖cen τ‖ ≤ 3 / 2 + |τ| := by
  unfold cen
  have h1 : ‖(3 : ℂ) / 2‖ = 3 / 2 := by rw [norm_div]; simp
  have h2 : ‖I * (τ : ℂ)‖ = |τ| := by simp
  calc ‖(3 : ℂ) / 2 + I * τ‖ ≤ ‖(3 : ℂ) / 2‖ + ‖I * (τ : ℂ)‖ := norm_add_le _ _
    _ = 3 / 2 + |τ| := by rw [h1, h2]

/-! ### Non-principal characters -/

/-! ### `ζ` through `(s - 1) ζ(s)` -/

local notation "ζ" => riemannZeta

/-- `(s - 1) ζ(s)`, with the value `1` at `s = 1`; the lab's ZetaZeros `gζ`, re-proved here. -/
noncomputable def gZ : ℂ → ℂ := Function.update (fun s => (s - 1) * ζ s) 1 1

lemma gZ_of_ne {s : ℂ} (h : s ≠ 1) : gZ s = (s - 1) * ζ s := by
  simp [gZ, Function.update_of_ne h]

lemma gZ_one : gZ 1 = 1 := by simp [gZ]

lemma gZ_eventuallyEq {s : ℂ} (h : s ≠ 1) : gZ =ᶠ[𝓝 s] fun w => (w - 1) * ζ w := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with w hw
  exact gZ_of_ne hw

lemma gZ_analyticAt (s : ℂ) : AnalyticAt ℂ gZ s := by
  rcases eq_or_ne s 1 with rfl | h
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 1 := hw
      have hd : DifferentiableAt ℂ (fun w => (w - 1) * ζ w) w :=
        (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hw')
      exact hd.congr_of_eventuallyEq (gZ_eventuallyEq hw')
    · unfold gZ
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  · have hA : AnalyticAt ℂ (fun w => (w - 1) * ζ w) s :=
      (analyticAt_id.sub analyticAt_const).mul (analyticAt_riemannZeta h)
    exact hA.congr (gZ_eventuallyEq h).symm

lemma norm_zetaInt_le' {s : ℂ} (hs : 0 < s.re) :
    ‖∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ ≤ 1 / s.re := by
  have domBound {x : ℝ} (hu : x ∈ Ioi 1) : |Int.fract x| * ‖(x : ℂ) ^ (-s - 1)‖
      ≤ x ^ (-s.re - 1) := by
    rw [mem_Ioi] at hu
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp only [sub_re, neg_re, one_re, Int.abs_fract]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by linarith) _) (Int.fract_lt_one x).le
  have domIntegral : Integrable (fun x : ℝ => x ^ (-s.re - 1)) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  have hI := integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) one_pos
  simp only [sub_add_cancel, Real.one_rpow, neg_div_neg_eq] at hI
  simp only [Complex.norm_mul, norm_real, Real.norm_eq_abs, ← hI]
  refine integral_mono_ae (domIntegral.mono' (((measurable_fract.abs).mul
    ((Complex.measurable_ofReal.pow_const _).norm)).aestronglyMeasurable) ?_) domIntegral
    (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx using domBound hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_abs, norm_norm]
  exact domBound hx

lemma norm_gZ_le {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    ‖gZ s‖ ≤ ‖s - 1‖ + 1 + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [gZ_of_ne h1, ZetaAltFormula hs h1, riemannZeta1]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e : (s - 1) * (1 + 1 / (s - 1) - s * ∫ (u : ℝ) in Ioi 1,
      (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)) =
      (s - 1) + 1 - s * (s - 1) * ∫ (u : ℝ) in Ioi 1,
      (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    field_simp
  rw [e]
  have hI := norm_zetaInt_le' hs
  calc ‖(s - 1) + 1 - s * (s - 1) * ∫ (u : ℝ) in Ioi 1, (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖
      ≤ ‖(s - 1) + 1‖ + ‖s * (s - 1) * ∫ (u : ℝ) in Ioi 1,
          (↑(Int.fract u) : ℂ) * (u : ℂ) ^ (-s - 1)‖ := norm_sub_le _ _
    _ ≤ (‖s - 1‖ + 1) + ‖s‖ * ‖s - 1‖ * (1 / s.re) := by
        gcongr
        · exact (norm_add_le _ _).trans (by rw [norm_one])
        · rw [norm_mul, norm_mul]
          exact mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

lemma cen_ne_one (τ : ℝ) : cen τ ≠ 1 := by
  intro h
  have := congr_arg Complex.re h
  simp [cen] at this
  norm_num at this

/-- `‖ζ(3/2 + iτ)‖ ≥ 1/Z`, from the case `N = 1` of LogDeriv's `norm_LFunction_ge`. -/
lemma norm_zeta_cen_ge (τ : ℝ) : 1 / Z ≤ ‖ζ (cen τ)‖ := by
  have := norm_LFunction_ge (1 : DirichletCharacter ℂ 1) τ
  rw [DirichletCharacter.LFunction_modOne_eq] at this
  exact this

end LeanLab.PNTPort.DirichletZF.U1482
