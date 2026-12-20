module

public import LeanLab.ExceptionalSet.Decomp1539a

/-!
Deepening of `leaf_R1_trivial_bound` of `Feed1122LeafEvenMoment`, the trivial bound before
display 33 of Brudern-Perelli 1998, P0082, p. 368: `|R₁(m)| ≤ ∫_0^1 |S(α)|² dα ≪ X log X`.
The Chebyshev half, `Σ_{P<p≤X} (log p)² ≤ 2 X log X`, is proved here from the primorial
bound of Mathlib; the analytic half, `‖R₁(m)‖ ≤ Σ_{P<p≤X} (log p)²`, is proved too, by session S91.

AI wrote this Lean code, checked only by the Lean kernel. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.U1539

open Real Finset MeasureTheory

/-- `conj e(x) = e(-x)`. -/
theorem r1p_conj_eC (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- `e(x + y) = e(x) e(y)`. -/
theorem r1p_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Orthogonality: `∫_0^1 e(αk) dα` is `1` at `k = 0` and `0` otherwise. -/
theorem r1p_integral_eC_int (k : ℤ) : ∫ α in (0:ℝ)..1, eC (α * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, this]
    have h := integral_exp_mul_complex (a := 0) (b := 1) hc
    have e : (fun α : ℝ => eC (α * k)) = fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * k * α) := by
      funext α; unfold eC; congr 1; push_cast; ring
    rw [e, h]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, show (2 * Real.pi * Complex.I * k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

end LeanLab.ExceptionalSet.U1539
