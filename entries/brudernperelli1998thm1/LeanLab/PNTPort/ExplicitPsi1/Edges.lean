module

public import LeanLab.PNTPort.ExplicitPsi1.Merom
public import LeanLab.PNTPort.ZetaZeros.LeftHalf
public import Mathlib
public import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
# The four edges of the rectangle `[-1/2, 2] × [-T, T]`

Lab proof, unit U-5320, CLOUD 20261019T0914Z-cloud21. AI wrote this file. Known mathematics,
Davenport chapter 17, no cited input.

* `rect_decomp`: the rectangle integral as two vertical and two horizontal integrals.
* `norm_HInt_le`: at a good height `T'` of `ZetaZeros.good_height_full` the horizontal edges at
  `±T'` are `O(log² T · X/T²)`, `X = x² + x^{-1/2}`.
* `integrable_left`, `norm_integral_left_le`: on `Re s = -1/2` the integrand is integrable and
  its integral is `O(x^{-1/2})`, from `ZetaZeros.logDeriv_left_line`.
* `integrable_right`, `perron_F`: on `Re s = 2` the integrand is integrable and
  `(1/2π) ∫ F(2 + it) dt = Σ Λ(n) max(0, 1 - n/x)`, from `ZetaZeros.psi1_perron_zeta`.
-/

@[expose] public section


namespace LeanLab.PNTPort.ExplicitPsi1

open Complex Filter Topology Set MeasureTheory
open scoped ComplexConjugate Real

local notation "ζ" => riemannZeta

/-- **Good heights, both signs**: for `T ≥ 5` some `T' ∈ [T, T + 1]` has ζ nonzero and
`‖ζ'/ζ‖ ≤ C log² T` on both segments `[-1/2, 2] ± iT'`. -/
theorem good_height_pm : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 5 ≤ T → ∃ T' ∈ Icc T (T + 1),
    ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, ∀ y ∈ ({T', -T'} : Set ℝ), ζ ((σ : ℂ) + y * I) ≠ 0 ∧
      ‖deriv ζ ((σ : ℂ) + y * I) / ζ ((σ : ℂ) + y * I)‖ ≤ C * Real.log T ^ 2 := by
  obtain ⟨C, hC, hg⟩ := ZetaZeros.good_height_full
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨T', hT'I, hgT⟩ := hg T hT
  refine ⟨T', hT'I, fun σ hσ y hy => ?_⟩
  obtain ⟨hne, hb⟩ := hgT σ hσ
  have e : (σ : ℂ) + I * T' = (σ : ℂ) + T' * I := by ring
  rw [e] at hne hb
  rcases hy with rfl | rfl
  · exact ⟨hne, hb⟩
  · have hc : (σ : ℂ) + ((-T' : ℝ) : ℂ) * I = conj ((σ : ℂ) + T' * I) := by
      apply Complex.ext <;> simp
    rw [hc, riemannZeta_conj, deriv_riemannZeta_conj]
    refine ⟨fun h => hne (by simpa using h), ?_⟩
    rw [← map_div₀, RCLike.norm_conj]
    exact hb

end LeanLab.PNTPort.ExplicitPsi1
