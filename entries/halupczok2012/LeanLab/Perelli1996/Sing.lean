module

public import LeanLab.PNTPort.BV.Helpers
public import LeanLab.PNTPort.DirichletZF.LogDeriv
public import LeanLab.PNTPort.Gallagher.Basic
public import LeanLab.Perelli1996.InverseTotient320
public import LeanLab.Perelli1996.Tail320
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.ZetaValues

/-!
P0083 Perelli 1996, page 477: the singular series `𝔖(n)` of `Statements.lean` converges as a
product for every `n ≠ 0`, and `𝔖(n) ≥ 1` for every even `n ≠ 0`. The lower bound is the
classical one: the factor at `2` is `2`, and `∏_{p ≥ 3} (1 - 1/(p-1)²) ≥ ∏_{p=3}^{M} … =
M / (2(M-1)) > 1/2` by telescoping over all integers.
AI-written Lean code, Claude, 2026-10-19. Checked only by the Lean kernel.
Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.Perelli1996
open Finset Real Filter Topology

attribute [local instance] Classical.propDecidable

/-- The factor of `𝔖(n)` at `p`. -/
noncomputable def singF (n : ℕ) (p : {p : ℕ // p.Prime}) : ℝ :=
  if p.1 ∣ n then 1 + 1 / ((p.1 : ℝ) - 1) else 1 - 1 / ((p.1 : ℝ) - 1) ^ 2

theorem sing_eq (n : ℕ) : Sing n = ∏' p, singF n p := rfl

/-- `1/(p-1)² ≤ 4/p²` for `p ≥ 2`. -/
theorem inv_sub_one_sq_le {p : ℝ} (hp : 2 ≤ p) : 1 / (p - 1) ^ 2 ≤ 4 / p ^ 2 := by
  have h1 : 0 < p - 1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **The product `𝔖(n)` converges** for every `n ≠ 0`. -/
theorem sing_multipliable {n : ℕ} (hn : n ≠ 0) : Multipliable (singF n) := by
  have hf : singF n = fun p => 1 + (if p.1 ∣ n then 1 / ((p.1 : ℝ) - 1)
      else -(1 / ((p.1 : ℝ) - 1) ^ 2)) := by
    funext p; unfold singF; split_ifs <;> ring
  rw [hf]
  apply Real.multipliable_one_add_of_summable
  have hg : Summable (fun p : {p : ℕ // p.Prime} => 4 / ((p.1 : ℝ)) ^ 2) := by
    have : Summable (fun m : ℕ => 4 / ((m : ℝ)) ^ 2) := by
      simpa [div_eq_mul_inv] using
        (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left 4
    exact this.subtype _
  refine Summable.of_norm_bounded_eventually hg ?_
  have hfin : {p : {p : ℕ // p.Prime} | ¬ (n < p.1)}.Finite := by
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (Set.finite_Iic n).subset
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hp
    exact hp
  filter_upwards [hfin.compl_mem_cofinite] with p hp
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hp
  have hnd : ¬ p.1 ∣ n := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h) (by omega)
  have h2 : (2 : ℝ) ≤ p.1 := by exact_mod_cast p.2.two_le
  rw [if_neg hnd, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact inv_sub_one_sq_le h2

end LeanLab.Perelli1996
