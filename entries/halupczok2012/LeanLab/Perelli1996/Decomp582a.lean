module

public import LeanLab.PNTPort.DirichletZF.U1482Jensen
public import LeanLab.Perelli1996.Series320
public import LeanLab.Perelli1996.TotientRatio320
public import LeanLab.PerelliPintz1992.Statements
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.Polynomial.IntegralNormalization
public import Mathlib.Tactic

/-!
Perelli 1996, pages 484, 485 and 487, equations 18 through 25 and 31 through 32.
Supply the shorter window through explicit character and density inputs.
AI wrote the Lean code. Binary Goldbach is open.
-/

@[expose] public section

namespace LeanLab.Perelli1996.Decomp582a
open Finset Real Polynomial MeasureTheory
open LeanLab.Perelli1996.Decomp88
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 484 below equation 15. The character sum W with the existing inclusive
zero endpoint and the unweighted geometric principal kernel. -/
def twistedRemainder (M : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (η : ℝ) : ℂ :=
  (∑ n ∈ range (M + 1), (Λ n : ℂ) * χ n * Kernel.e ((n : ℝ) * η)) -
    if χ = 1 then Kernel.T 0 (M + 1) η else 0

/-- Page 484 definition of W. Each finite character remainder is continuous. -/
theorem continuous_twistedRemainder (M : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Continuous (twistedRemainder M χ) := by
  classical
  unfold twistedRemainder
  split_ifs <;> simp only [Kernel.T, Kernel.e] <;> fun_prop

/-- Page 485 equation 21, derived principal character normalization.
The extra Euler factors preserve zeros and their multiplicities in the positive
half plane away from the pole at one. -/
theorem principal_zero_transfer (q : ℕ) [NeZero q] (ρ : ℂ)
    (hρ0 : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    ((1 : DirichletCharacter ℂ q).LFunction ρ = 0 ↔ riemannZeta ρ = 0) ∧
      analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) ρ =
        analyticOrderNatAt riemannZeta ρ := by
  let E : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))
  have hE : E ρ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hn : ‖(p : ℂ) ^ (-ρ)‖ < 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp0,
        Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    intro he
    have he' : (p : ℂ) ^ (-ρ) = 1 := (sub_eq_zero.mp he).symm
    rw [he', norm_one] at hn
    exact (lt_irrefl 1) hn
  have hFact (z : ℂ) (hz : z ≠ 1) :
      (1 : DirichletCharacter ℂ q).LFunction z = E z * riemannZeta z := by
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := q) hz
  refine ⟨?_, ?_⟩
  · rw [hFact ρ hρ1, mul_eq_zero, or_iff_right hE]
  · have hEa : AnalyticAt ℂ E ρ := by
      apply Finset.analyticAt_fun_prod
      intro p hp
      have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      have hps : (p : ℂ) ∈ Complex.slitPlane := Complex.natCast_mem_slitPlane.mpr
        (Nat.prime_of_mem_primeFactors hp).ne_zero
      fun_prop
    have hZa : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta ρ hρ1
    have he : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) =ᶠ[nhds ρ]
        (fun z => E z * riemannZeta z) := by
      filter_upwards [eventually_ne_nhds hρ1] with z hz
      exact hFact z hz
    unfold analyticOrderNatAt
    congr 1
    rw [analyticOrderAt_congr he]
    change analyticOrderAt (E * riemannZeta) ρ = _
    rw [analyticOrderAt_mul hEa hZa,
      analyticOrderAt_eq_zero.mpr (Or.inr hE), zero_add]

/-- Page 485 equation 21, derived local total zero count.
The existing Jensen estimate covers every character after the principal
Euler factors are removed. This is not a saving in the real part. -/
theorem zero_order_window_bound (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧
      ρ.re < 1 ∧ |ρ.im - τ| ≤ 1 / 2) :
    (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * q * (|τ| + 4) ^ 2) /
        Real.log (7 / 6) := by
  classical
  by_cases hχ : χ = 1
  · subst χ
    have htr (ρ : ℂ) (hρ : ρ ∈ S) := principal_zero_transfer q ρ
      (by linarith [(hS ρ hρ).2.1])
      (by intro he; have hh := (hS ρ hρ).2.2.1; simp [he] at hh)
    have heq : (∑ ρ ∈ S,
        (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) ρ : ℝ)) =
        ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      exact_mod_cast (htr ρ hρ).2
    rw [heq]
    have hmem : ∀ ρ ∈ S, ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW riemannZeta τ := by
      intro ρ hρ
      exact ⟨(htr ρ hρ).1.mp (hS ρ hρ).1, (hS ρ hρ).2⟩
    have hb := (LeanLab.PNTPort.DirichletZF.U1482.rw_count_zeta τ).2 S hmem
    apply hb.trans
    apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 7 / 6)).le
    have hZ := LeanLab.PNTPort.DirichletZF.Z_pos
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    apply Real.log_le_log (by positivity)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq1
        (show 0 ≤ 24 * LeanLab.PNTPort.DirichletZF.Z by positivity))
      (sq_nonneg (|τ| + 4))
    simpa only [mul_one] using hm
  · exact (LeanLab.PNTPort.DirichletZF.U1482.rw_count_L hχ τ).2 S hS

end
end LeanLab.Perelli1996.Decomp582a
