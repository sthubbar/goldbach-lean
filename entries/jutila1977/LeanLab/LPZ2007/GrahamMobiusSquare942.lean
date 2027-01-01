module

public import LeanLab.LPZ2007.GrahamMobiusLaplace942
public import LeanLab.LPZ2007.GrahamPlancherel942
public import LeanLab.LPZ2007.GrahamZeta942
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
Square integrability of the reciprocal Möbius sum on the logarithmic scale.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Filter MeasureTheory
open scoped FourierTransform Topology

/-- The damped Fourier transforms admit a common square-integrable envelope.
This applies the two reciprocal zeta bounds used in the sharp cutoff analysis. -/
theorem graham_damped_mobius_fourier_decay :
    ∃ A > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℝ,
      ‖𝓕 (grahamDampedMobius ε) t‖ ≤ A * (1 + |t|) ^ (-(3 : ℝ) / 4) := by
  obtain ⟨B, hB, hcompact⟩ := graham_zeta_laplace_compact_bound 9
  obtain ⟨C, hC, hhigh⟩ := graham_zeta_laplace_high
  let M := max B C
  let A := M * (2 : ℝ) ^ ((3 : ℝ) / 4)
  have hM : 0 < M := hB.trans_le (le_max_left _ _)
  refine ⟨A, by positivity, ?_⟩
  intro ε hε hε₁ t
  let s : ℂ := (ε : ℂ) + (2 * Real.pi * t : ℝ) * Complex.I
  have hs : s.re = ε := by simp [s]
  have him : |s.im| = (2 * Real.pi) * |t| := by
    simp [s, abs_mul, abs_of_nonneg Real.pi_pos.le]
  rw [graham_damped_mobius_fourier hε, one_div]
  change ‖(s * riemannZeta (1 + s))⁻¹‖ ≤ _
  have hpack {x : ℝ} (hx : 0 < x) (hx₂ : (1 + |t|) / 2 ≤ x) :
      M * x ^ (-(3 : ℝ) / 4) ≤ A * (1 + |t|) ^ (-(3 : ℝ) / 4) := by
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hx₂ (by norm_num)) hM.le).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv]
    change M * ((1 + |t|) ^ (-(3 : ℝ) / 4) * ((2 : ℝ) ^ (-(3 : ℝ) / 4))⁻¹) = _
    rw [show -(3 : ℝ) / 4 = -(3 / 4) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      inv_inv]
    dsimp [A]
    ring
  by_cases ht : |t| ≤ 1
  · have hnorm : ‖s‖ ≤ 9 := by
      calc
        _ ≤ ‖(ε : ℂ)‖ + ‖(2 * Real.pi * t : ℝ) * Complex.I‖ := norm_add_le _ _
        _ = ε + (2 * Real.pi) * |t| := by
          simp [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg hε.le, abs_of_nonneg Real.pi_pos.le]
        _ ≤ 9 := by nlinarith [Real.pi_lt_four, Real.pi_pos, abs_nonneg t]
    calc
      _ ≤ B := hcompact s (hs ▸ hε) hnorm
      _ ≤ M * (1 : ℝ) ^ (-(3 : ℝ) / 4) := by simpa only [Real.one_rpow, mul_one] using (le_max_left B C : B ≤ M)
      _ ≤ _ := hpack zero_lt_one (by linarith)
  · have ht' : 1 < |t| := lt_of_not_ge ht
    have hgt : 3 < |s.im| := by rw [him]; nlinarith [Real.pi_gt_three]
    calc
      _ ≤ C * |s.im| ^ (-(3 : ℝ) / 4) := hhigh s (hs ▸ hε) (hs ▸ hε₁) hgt
      _ ≤ M * |s.im| ^ (-(3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ ≤ _ := hpack (by linarith) (by rw [him]; nlinarith [Real.pi_gt_three])

/-- The reciprocal Möbius sum at an exponential argument belongs to L2 on
the logarithmic scale, without damping. -/
theorem graham_reciprocal_mobius_memLp :
    MemLp (fun v : ℝ ↦ grahamReciprocalMobius (Real.exp v)) 2 volume := by
  obtain ⟨A, hA, hdecay⟩ := graham_damped_mobius_fourier_decay
  let W (t : ℝ) := A * (1 + |t|) ^ (-(3 : ℝ) / 4)
  have hW : MemLp W 2 volume := by
    have hWm : AEStronglyMeasurable W volume := by
      have hm : Measurable W := by unfold W; fun_prop
      exact hm.aestronglyMeasurable
    apply (memLp_two_iff_integrable_sq_norm hWm).2
    have hi : Integrable (fun t : ℝ ↦ A ^ 2 * (1 + |t|) ^ (-(3 : ℝ) / 2)) := by
      simpa [Real.norm_eq_abs, neg_div] using
        (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)).const_mul
          (A ^ 2)
    convert hi using 1
    ext t
    rw [Real.norm_of_nonneg (show 0 ≤ W t by dsimp [W]; positivity)]
    dsimp only [W]
    rw [mul_pow, ← Real.rpow_natCast ((1 + |t|) ^ (-(3 : ℝ) / 4)),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hrec : Measurable grahamReciprocalMobius := by
    change Measurable (fun u : ℝ ↦
      (fun N : ℕ ↦ ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) / n) ⌊u⌋₊)
    exact (measurable_of_countable
      (fun N : ℕ ↦ ∑ n ∈ Finset.Ioc 0 N, (ArithmeticFunction.moebius n : ℂ) / n)).comp
      measurable_id.nat_floor
  have hdmeas (ε : ℝ) : AEStronglyMeasurable (grahamDampedMobius ε) volume := by
    unfold grahamDampedMobius
    exact ((hrec.comp Real.measurable_exp).mul (by fun_prop)).aestronglyMeasurable
  have hbound (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
      eLpNorm (grahamDampedMobius ε) 2 volume ≤ eLpNorm W 2 volume := by
    let f := grahamDampedMobius ε
    have hf : Integrable f := graham_damped_mobius_integrable hε
    have hfm : MemLp f 2 volume := by
      apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
      refine (hf.norm.const_mul (1 + ε⁻¹)).mono'
        (by
          exact (hf.aestronglyMeasurable.norm.mul hf.aestronglyMeasurable.norm).congr
            (Eventually.of_forall fun x ↦ by simp [pow_two])) ?_
      filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two]
      exact mul_le_mul_of_nonneg_right (graham_damped_mobius_norm_le hε v) (norm_nonneg _)
    have hfc : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
    have hh : MemLp (𝓕 f) 2 volume :=
      hW.mono' hfc.aestronglyMeasurable (Eventually.of_forall (hdecay ε hε hε₁))
    rw [← graham_plancherel_eLpNorm hf hfm hh]
    exact eLpNorm_mono_ae_real hfc.aestronglyMeasurable
      (Eventually.of_forall (hdecay ε hε hε₁))
  have hm : AEStronglyMeasurable (fun v : ℝ ↦ grahamReciprocalMobius (Real.exp v)) volume :=
    (hrec.comp Real.measurable_exp).aestronglyMeasurable
  refine lt_of_le_of_lt ?_ hW.eLpNorm_lt_top
  refine Lp.eLpNorm_le_of_ae_tendsto (u := 𝓝[>] (0 : ℝ)) (f := grahamDampedMobius) ?_ hdmeas hm ?_
  · have hl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hl] with ε hε hε₁
    exact hbound ε hε hε₁.le
  · filter_upwards with v
    have hc : Continuous (fun ε : ℝ ↦ grahamDampedMobius ε v) := by
      unfold grahamDampedMobius
      fun_prop
    simpa [grahamDampedMobius] using
      (hc.continuousAt (x := (0 : ℝ))).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

end LeanLab.LPZ2007.SplitDensity837
