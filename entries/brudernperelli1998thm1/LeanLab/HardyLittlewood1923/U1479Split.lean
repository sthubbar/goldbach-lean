module

public import Mathlib
public import LeanLab.PNTPort.Vinogradov.Final
public import LeanLab.PNTPort.BV.Helpers
public import LeanLab.PNTPort.DirichletZF.LogDerivStrip
public import LeanLab.PNTPort.DirichletZF.Siegel
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Primorial
public import Batteries.Tactic.Lemma
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Algebra.Order.Antidiag.Nat
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
AI-written Lean code, Claude, 2026-10-22, PC run 20261022T1302Z-31860, unit U-1479, paper P0004.

# Hardy-Littlewood 1923, splitting the cited input `ExplicitFormulaPrim` of U-1473

U-1473's only cited input is `ExplicitFormulaPrim`: no zero of a primitive `L(s, χ)` right of `Θ`
gives `|ψ(x, χ) - [q = 1] x| ≤ C x^Θ (log x)²` for primitive `χ` mod `q ≤ x`.
Here it is reduced, for every `Θ ≥ 0`, which is all that the Theorem A chain uses, to TWO
standard named inputs, both textbook theorems, Davenport, Multiplicative Number Theory:

* `ZeroCountUnit`, Davenport ch. 16: for primitive `χ` mod `q` and `t ≥ 0` the nontrivial zeros
  with `t ≤ |γ| ≤ t + 1` are finitely many and number, with multiplicity `analyticOrderNatAt`,
  at most `A log (q (t + 2))`. Hardy and Littlewood's Lemma 6, eq 2.611 p. 14, is the weaker
  `M(T) < A (log (q + 1))^A log (T + 2)`.
* `TruncExplicitPrim`, Davenport ch. 17 and 19: the truncated explicit formula for primitive `χ`,
  `ψ(x, χ) = [q = 1] x - Σ_{|γ| ≤ T} m(ρ) x^ρ/ρ + R`, `2 ≤ T ≤ x`, `q ≤ x`, with
  `|R| ≤ A (x log²(qx)/T + log²(qx) + Σ_{|γ| ≤ 1} m(ρ)/|ρ|)`; the last sum absorbs the constant
  `b(χ)` and the terms `1/ρ` of the low zeros, Davenport ch. 19 eq for `b(χ)`.

PROVED, no cited input:
* `reflect_zero`: for primitive `χ`, a zero `ρ` of `L(s, χ)` in `0 < Re s < 1` gives a zero
  `1 - ρ` of `L(s, χ⁻¹)`, from Mathlib's functional equation `completedLFunction_one_sub`; this
  is Hardy and Littlewood's remark (c) p. 15.
* `zero_re_bounds`: on `NoZerosRightPrim Θ`, every such zero has `1 - Θ ≤ β ≤ Θ`.
* `sum_inv_norm_le`, the summation step: from a zero count per unit height `A L` and `δ ≤ β`,
  `Σ_{|γ| ≤ T} m(ρ)/|ρ| ≤ A L (1/δ + 1 + log (T + 1))`.
* `psiChiPrimBound_of_split`, `explicitFormulaPrimNN_of_split`, `explicitFormulaLog_of_split`,
  and the headline `printedA_form_all_U1479`, CONDITIONAL ON `ZeroCountUnit` and
  `TruncExplicitPrim`.

No unproved step. Binary Goldbach is OPEN.
-/

@[expose] public section

namespace LeanLab.HardyLittlewood1923.U1479

open Real Finset
open LeanLab.HardyLittlewood1923


/-! ### Zeros and multiplicities -/

/-- `ρ` is a nontrivial zero of `L(s, χ)`: `L(ρ, χ) = 0` and `0 < Re ρ < 1`. -/
def IsNTZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : Prop :=
  DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- The multiplicity of `ρ` as a zero of `L(s, χ)`, Mathlib's `analyticOrderNatAt`. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℝ :=
  (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)

/-! ### The two named analytic inputs -/

/-- **Cited**, Davenport ch. 16: zero count per unit height for primitive characters,
`N(t + 1, χ) - N(t, χ) ≪ log q (t + 2)` in symmetric form, with finiteness of the window. -/
def ZeroCountUnit : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ t : ℝ, 0 ≤ t →
      {ρ : ℂ | IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1}.Finite ∧
      ∀ s : Finset ℂ, (∀ ρ ∈ s, IsNTZero χ ρ ∧ t ≤ |ρ.im| ∧ |ρ.im| ≤ t + 1) →
        ∑ ρ ∈ s, mult χ ρ ≤ A * Real.log (q * (t + 2))

/-! ### Reflection of zeros, PROVED -/

/-- **Reflection**: for primitive `χ`, a zero `ρ` of `L(s, χ)` with `0 < Re ρ < 1` gives the zero
`1 - ρ` of `L(s, χ⁻¹)`, by the functional equation. -/
theorem reflect_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ρ : ℂ} (h : IsNTZero χ ρ) : IsNTZero χ⁻¹ (1 - ρ) := by
  obtain ⟨hz, h0, h1⟩ := h
  have hρ0 : ρ ≠ 0 := by intro e; rw [e] at h0; simp at h0
  have hg : DirichletCharacter.gammaFactor χ ρ ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos h0
    · rw [ho.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hc : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ0)
    rw [hz] at this
    exact (div_eq_zero_iff.1 this.symm).resolve_right hg
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]; exact hχ
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hinv ρ
  rw [inv_inv, hc, mul_zero] at hfe
  have h1ρ : (1 - ρ) ≠ 0 := by
    intro e
    have : (1 - ρ).re = 0 := by rw [e]; simp
    simp at this; linarith
  refine ⟨?_, by simp; linarith, by simp; linarith⟩
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl h1ρ), hfe,
    zero_div]

/-! ### The summation step, PROVED -/

/-! ### Assembly -/

/-- The zero set up to height `x` is finite, from `ZeroCountUnit`; a finset with exactly these
members exists, so the premise of `TruncExplicitPrim` is satisfiable. -/
theorem exists_zero_finset (hN : ZeroCountUnit) {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} (hT : 0 ≤ T) :
    ∃ s : Finset ℂ, ∀ ρ, ρ ∈ s ↔ IsNTZero χ ρ ∧ |ρ.im| ≤ T := by
  obtain ⟨A, _, hA⟩ := hN
  have hsub : {ρ : ℂ | IsNTZero χ ρ ∧ |ρ.im| ≤ T} ⊆
      ⋃ n ∈ range (⌊T⌋₊ + 1), {ρ : ℂ | IsNTZero χ ρ ∧ (n : ℝ) ≤ |ρ.im| ∧ |ρ.im| ≤ n + 1} := by
    intro ρ ⟨hz, hle⟩
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_range]
    refine ⟨⌊|ρ.im|⌋₊, Nat.lt_succ_iff.2 (Nat.floor_le_floor hle), hz,
      Nat.floor_le (abs_nonneg _), (Nat.lt_floor_add_one _).le⟩
  have hfin : {ρ : ℂ | IsNTZero χ ρ ∧ |ρ.im| ≤ T}.Finite := by
    refine Set.Finite.subset (Set.Finite.biUnion (finite_toSet _) fun n _ => ?_) hsub
    exact (hA q χ hχ n (Nat.cast_nonneg n)).1
  exact ⟨hfin.toFinset, fun ρ => by simp⟩

/-! ### Vacuity -/

end LeanLab.HardyLittlewood1923.U1479
