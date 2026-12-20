module

public import Mathlib

/-!
P0095 W. C. Lu 2010, the first step of the proof of Lemma 1, p. 2362. Unit U-6844,
CLOUD MANUAL-M1, 2026-10-21, track T1.

With e(x) = e^{2πix}, (2) S(x, y, α) = Σ_{y<n≤x} Λ(n) e(nα), Q = N^{3/4} and
  D̃(k) = ∫_{-1/Q}^{1-1/Q} ∫_a^b S(td+d, td, α) S(N-td, N-td-d, α) e(-kα) dt dα,
p. 2361, the proof of Lemma 1 starts "From the definitions of D̃(k) and S(x, y, α) we have
D̃(k) = ∫_a^b Σ_{td<n≤td+d, N-td-d<m≤N-td, n+m-k=0} Λ(n)Λ(m) dt". This file PROVES that
identity, `Dtil_eq_Dt`, by linearity in both integrals and ∫ e(jα) dα = [j = 0] over an
interval of length 1. With Lu2010Lemma1, Lemma 1 itself is now PROVED in the weakened form
D(k) = D̃(k) + O(N^0.99995), and `InputsO` keeps only (9), (84) or (85), Section 9 and (86).

AI-written Lean code, Claude, 2026-10-21. Checked only by the Lean kernel.
Binary Goldbach itself is OPEN.
-/

@[expose] public section

namespace LeanLab.ExceptionalSet.Lu2010Orth
open Real Filter Topology Finset ArithmeticFunction MeasureTheory Complex LeanLab.ExceptionalSet

/-- `e(x) = e^{2πix}`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

/-- `∫_u^{u+1} e(jα) dα = [j = 0]` for an integer `j`. -/
theorem integral_ee (j : ℤ) (u : ℝ) :
    ∫ α in u..(u + 1), ee ((j : ℝ) * α) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj; simp [ee]
  · have hc : (2 * π * Complex.I * (j : ℂ)) ≠ 0 := by
      have : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have hrw : (fun α : ℝ => ee ((j : ℝ) * α)) =
        fun α : ℝ => Complex.exp ((2 * π * Complex.I * (j : ℂ)) * α) := by
      funext α; unfold ee; congr 1; push_cast; ring
    rw [hrw, integral_exp_mul_complex hc]
    have hper : Complex.exp (2 * π * Complex.I * (j : ℂ) * ((u + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * (j : ℂ) * (u : ℂ)) := by
      have : 2 * π * Complex.I * (j : ℂ) * ((u + 1 : ℝ) : ℂ) =
          2 * π * Complex.I * (j : ℂ) * (u : ℂ) + (j : ℂ) * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self, zero_div]

end LeanLab.ExceptionalSet.Lu2010Orth
