module

public import LeanLab.ExceptionalSet.WindowParseval264

/-!
Finite weighted Gallagher inequality with arbitrary real frequencies.
Source: Coppola and Laporta, arXiv 1411.1739, page 2 display triple star
and page 5 Plancherel proof. The weight is assumed to be in L1 and L2.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section


open MeasureTheory FourierTransform
open scoped ENNReal

namespace LeanLab.ExceptionalSet.WeightedGallagher264

/-- The Fourier integral of finite weighted translates factors into the weight transform
and the exponential sum. -/
theorem fourier_sum_translates {ι : Type*} (s : Finset ι) (ν : ι → ℝ) (a : ι → ℂ)
    (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) :
    𝓕 (fun x => ∑ n ∈ s, a n * f (x - ν n)) t =
      (∑ n ∈ s, a n * Complex.exp ((-2 * Real.pi * t * Complex.I) * ν n)) * 𝓕 f t := by
  have hi (n : ι) : Integrable (fun x => a n * f (x - ν n)) := by
    simpa only [sub_eq_add_neg] using (hf.comp_add_right (-ν n)).const_mul (a n)
  rw [Real.fourier_eq]
  simp only [Finset.smul_sum]
  rw [integral_finsetSum]
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n hn
    have ht := congrFun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ ℝ) f (-ν n)) t
    have ht' : 𝓕 (fun x => f (x - ν n)) t =
        Complex.exp ((-2 * Real.pi * t * Complex.I) * ν n) * 𝓕 f t := by
      have he : (2 : ℂ) * Real.pi * (-((ν n : ℝ) : ℂ) * t) * Complex.I =
          (-2 * Real.pi * t * Complex.I) * ν n := by ring
      simpa only [Real.fourier_eq, VectorFourier.fourierIntegral,
        Function.comp_apply, sub_eq_add_neg, innerₗ_apply_apply,
        Real.inner_apply, Circle.smul_def, Real.fourierChar_apply,
        Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, smul_eq_mul, he] using ht
    calc
      _ = a n * 𝓕 (fun x => f (x - ν n)) t := by
        rw [Real.fourier_eq, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        simp only [Circle.smul_def, smul_eq_mul]
        ring
      _ = _ := by rw [ht']; ring
  · intro n hn
    exact (VectorFourier.fourierIntegral_convergent_iff Real.continuous_fourierChar
      (L := innerₗ ℝ) (by fun_prop) t).2 (hi n)

end LeanLab.ExceptionalSet.WeightedGallagher264
