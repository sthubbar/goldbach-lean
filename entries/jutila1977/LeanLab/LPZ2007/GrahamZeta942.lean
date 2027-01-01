module

public import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
Uniform reciprocal zeta control for the Möbius transform.
AI wrote this Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.LPZ2007.SplitDensity837

open Complex

/-- The reciprocal zeta bound of order log to the seventh power holds across
the strip to the right of one. This supplies the zeta bound used on page 2
of de la Bretèche, Dress and Tenenbaum, arXiv:1902.09956. -/
theorem graham_zeta_inv_high :
    ∃ C > 0, ∀ σ t : ℝ, 1 < σ → σ ≤ 2 → 3 < |t| →
      ‖(riemannZeta ((σ : ℂ) + t * I))⁻¹‖ ≤ C * (Real.log |t|) ^ (7 : ℝ) := by
  obtain ⟨A, hA, C₀, hC₀, hnear⟩ := ZetaInvBnd
  obtain ⟨C₁, hC₁, hfar⟩ := ZetaInvBound2
  have hApos : 0 < A := hA.1
  let C := max C₀ (C₁ * A ^ (-(3 : ℝ) / 4))
  refine ⟨C, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro σ t hσ hσ₂ ht
  let L := Real.log |t|
  have hL : 0 < L := zero_lt_one.trans (logt_gt_one ht.le)
  have hthreshold : 0 < A / L ^ (9 : ℝ) := by positivity
  rw [norm_inv, ← one_div]
  by_cases hs : σ < 1 + A / L ^ (9 : ℝ)
  · exact (hnear σ t ht ⟨by linarith, hs⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hs' : A / L ^ (9 : ℝ) ≤ σ - 1 := by linarith
    have hpow :
        (A / L ^ (9 : ℝ)) ^ (-(3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) =
          A ^ (-(3 : ℝ) / 4) * L ^ (7 : ℝ) := by
      rw [Real.div_rpow hApos.le (by positivity), ← Real.rpow_mul hL.le, div_eq_mul_inv,
        ← Real.rpow_neg hL.le, mul_assoc, ← Real.rpow_add hL]
      norm_num
    have hmono := Real.rpow_le_rpow_of_nonpos hthreshold hs'
      (by norm_num : -(3 : ℝ) / 4 ≤ 0)
    calc
      _ ≤ C₁ * (σ - 1) ^ (-(3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) :=
        hfar ⟨hσ, hσ₂⟩ t ht
      _ ≤ C₁ * (A / L ^ (9 : ℝ)) ^ (-(3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono hC₁.le) (by positivity)
      _ = (C₁ * A ^ (-(3 : ℝ) / 4)) * L ^ (7 : ℝ) := by
        rw [mul_assoc, hpow, ← mul_assoc]
      _ ≤ C * L ^ (7 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- The reciprocal Laplace denominator decays at least as the negative three
quarters power of the height. Any exponent below one is available by
absorbing the logarithmic loss. -/
theorem graham_zeta_laplace_high :
    ∃ C > 0, ∀ s : ℂ, 0 < s.re → s.re ≤ 1 → 3 < |s.im| →
      ‖(s * riemannZeta (1 + s))⁻¹‖ ≤ C * |s.im| ^ (-(3 : ℝ) / 4) := by
  obtain ⟨C, hC, hζ⟩ := graham_zeta_inv_high
  refine ⟨C * (28 : ℝ) ^ (7 : ℝ), by positivity, ?_⟩
  intro s hs hs₁ ht
  let t := |s.im|
  have ht0 : 0 < t := by linarith
  have hsn : 0 < ‖s‖ := ht0.trans_le (Complex.abs_im_le_norm s)
  have hrep : (1 : ℂ) + s = ((1 + s.re : ℝ) : ℂ) + s.im * I := by
    apply Complex.ext <;> simp
  have hzinv := hζ (1 + s.re) s.im (by linarith) (by linarith) ht
  rw [← hrep] at hzinv
  have hlog : Real.log t ^ (7 : ℝ) ≤ (28 : ℝ) ^ (7 : ℝ) * t ^ ((1 : ℝ) / 4) := by
    calc
      _ ≤ (t ^ ((1 : ℝ) / 28) / (1 / 28)) ^ (7 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_rpow_div ht0.le (by norm_num)) (by norm_num)
      _ = _ := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul ht0.le]
        norm_num [mul_comm]
  rw [mul_inv_rev, norm_mul, norm_inv s]
  calc
    _ ≤ (C * Real.log t ^ (7 : ℝ)) * t⁻¹ :=
      mul_le_mul hzinv (inv_le_inv₀ hsn ht0 |>.mpr (Complex.abs_im_le_norm s))
        (by positivity) (mul_nonneg hC.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _))
    _ ≤ C * ((28 : ℝ) ^ (7 : ℝ) * t ^ ((1 : ℝ) / 4)) * t⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) (by positivity)
    _ = _ := by
      rw [← mul_assoc C, mul_assoc (C * _), ← Real.rpow_neg_one, ← Real.rpow_add ht0]
      norm_num [t]

end LeanLab.LPZ2007.SplitDensity837
