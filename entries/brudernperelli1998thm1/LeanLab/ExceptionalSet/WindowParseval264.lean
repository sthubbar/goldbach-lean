module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Fourier integral and L2 compatibility for Gallagher's finite windows.
Source: Gallagher 1970 Lemma 1 and Montgomery Topics Lemma 1.9.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


open MeasureTheory SchwartzMap FourierTransform
open scoped SchwartzMap Topology ContDiff ENNReal

namespace LeanLab.ExceptionalSet.WindowParseval264

/-- An integrable function has the same Fourier pairing as its L2 class. -/
theorem fourier_pairing (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2)
    (g : 𝓢(ℝ, ℂ)) :
    ∫ x : ℝ, g x * 𝓕 f x =
      ∫ x : ℝ, g x * (𝓕 (h₂.toLp f) : Lp ℂ 2) x := by
  have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
    (by fun_prop) g.integrable h₁
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    exact flip_innerₗ ℝ
  rw [hflip] at hswap
  have hd := congrArg (fun d : 𝓢'(ℝ, ℂ) => d g)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
  calc
    _ = ∫ x : ℝ, (𝓕 g) x * f x := by
      simpa only [SchwartzMap.fourier_coe, Real.fourier_eq,
        VectorFourier.fourierIntegral, innerₗ_apply_apply, smul_eq_mul] using hswap.symm
    _ = ∫ x : ℝ, (𝓕 g) x * (h₂.toLp f) x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = _ := by simpa only [smul_eq_mul] using hd

/-- The Fourier integral represents the Fourier transform of the L2 class. -/
theorem fourierIntegral_ae_eq (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp (𝓕 (h₂.toLp f))).locallyIntegrable (by norm_num))
  intro g hg hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  simpa using fourier_pairing f h₁ h₂ (hc'.toSchwartzMap hg')

/-- The Fourier integral of an interval indicator is an interval integral. -/
theorem fourier_interval (b c : ℝ) (hbc : b ≤ c) (z : ℂ) (t : ℝ) :
    𝓕 ((Set.Ico b c).indicator (fun _ : ℝ => z)) t =
      (∫ x in b..c, Complex.exp ((-2 * Real.pi * t * Complex.I) * x)) * z := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have he (x : ℝ) : Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) =
      Complex.exp ((-2 * Real.pi * t * Complex.I) * x) := by
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hind : (fun x : ℝ => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) *
      (Set.Ico b c).indicator (fun _ => z) x) =
      (Set.Ico b c).indicator (fun x => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) * z) := by
    funext x
    by_cases hx : x ∈ Set.Ico b c <;> simp [Set.indicator, hx]
  rw [hind]
  rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hbc, intervalIntegral.integral_mul_const]

/-- The Fourier integral of an L1 intersect L2 function belongs to L2. -/
theorem fourierIntegral_memLp (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
    MemLp (𝓕 f) 2 :=
  (memLp_congr_ae (fourierIntegral_ae_eq f h₁ h₂)).mpr (Lp.memLp _)

end LeanLab.ExceptionalSet.WindowParseval264
