module

public import LeanLab.BhowmikGrimmelt2026.Statements
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
Source checks and elementary support for the sharp primitive explicit formula.
P0029 page 11 display 3.5 is smoothed. The sharp route uses Davenport chapter 19.
The reciprocal zero terms at small height must be retained before absorption.
AI wrote the Lean code. Goldbach is open.
-/

@[expose] public section

namespace LeanLab.BhowmikGrimmelt2026

/-- Davenport chapter 19, the Gamma factor has no zero in the right half plane. -/
theorem gamma_factor_ne_zero541 {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  classical
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [Complex.add_re, Complex.one_re]
    linarith

/-- Davenport chapter 19, reflection of a primitive strip zero to the inverse character. -/
theorem primitive_zero_reflection541 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by
    intro h
    simpa [h] using h0
  have hc : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have h := χ.LFunction_eq_completed_div_gammaFactor ρ (Or.inl hρ0)
    rw [hρ] at h
    exact (div_eq_zero_iff).mp h.symm |>.resolve_right (gamma_factor_ne_zero541 χ h0)
  have hi : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact hχ
  have he := hi.completedLFunction_one_sub ρ
  simp only [inv_inv, hc, mul_zero] at he
  have hr : 1 - ρ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr), he, zero_div]


open MeasureTheory

end LeanLab.BhowmikGrimmelt2026
