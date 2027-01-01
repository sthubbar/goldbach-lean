module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Tactic

/-!
Plancherel in the pointwise integral convention used for the sharp Möbius
cutoff transform. AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open MeasureTheory
open scoped FourierTransform InnerProductSpace NNReal ENNReal

/-- The ordinary Fourier integral and the L2 Fourier transform have the same
square integral when both functions belong to L2 and the input belongs to L1.
This is the Plancherel step used with the half-line transform in Dress,
Iwaniec and Tenenbaum and in arXiv:1902.09956, page 3. -/
theorem graham_plancherel_eLpNorm {f : ℝ → ℂ} (hf : Integrable f)
    (hf₂ : MemLp f 2 volume) (hhat : MemLp (𝓕 f) 2 volume) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  let F : Lp (α := ℝ) ℂ 2 := hf₂.toLp f
  let G : Lp (α := ℝ) ℂ 2 := hhat.toLp (𝓕 f)
  have hFG : 𝓕 F = G := by
    apply (LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := volume) (p := 2)))
    change Lp.toTemperedDistribution (𝓕 F) = Lp.toTemperedDistribution G
    rw [← Lp.fourier_toTemperedDistribution_eq]
    ext g
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    calc
      _ = ∫ x, 𝓕 g x • f x := by
        apply integral_congr_ae
        filter_upwards [hf₂.coeFn_toLp] with x hx
        change 𝓕 g x • F x = _
        rw [hx]
      _ = ∫ x, g x • 𝓕 f x := by
        simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
          (L := innerₗ ℝ) Real.continuous_fourierChar continuous_inner g.integrable hf
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hhat.coeFn_toLp] with x hx
        change _ = g x • G x
        rw [hx]
  have hn : ‖G‖₊ = ‖F‖₊ := by
    apply NNReal.eq
    change ‖G‖ = ‖F‖
    rw [← hFG, Lp.norm_fourier_eq]
  calc
    eLpNorm (𝓕 f) 2 volume = ‖G‖ₑ := (Lp.enorm_toLp hhat).symm
    _ = ‖F‖ₑ := congrArg (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) hn
    _ = eLpNorm f 2 volume := Lp.enorm_toLp hf₂

end LeanLab.LPZ2007.SplitDensity837
