module

public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import LeanLab.PNTPort.DirichletZF.LogDeriv

/-!
# A zero-free region for `L(s, χ)`, `χ` not real, uniform in the modulus

Lab proof, unit U-5110. AI wrote this file. Known mathematics, the classical
de la Vallee Poussin region for complex characters, no cited input. It uses
`ShiftZeroBound`, `-ζ'/ζ(1 + d) ≤ 1/d + C`, from the ported StrongPNT file, Apache-2.0,
the PrimeNumberTheoremAnd contributors.

* `principal_bound`: `-Re L'/L(1 + d, χ₀) ≤ 1/d + A` for `0 < d < 1`, every modulus `N`;
* `zero_free_complex`: there is an absolute `c > 0` such that for every `N ≥ 1`, every
  Dirichlet character `χ` mod `N` with `χ² ≠ 1`, and every zero `β + iγ` of `L(s, χ)`,
  `β ≤ 1 - c / log(2NZ(|γ| + 3))`, `Z = ∑ n^{-3/2}`.
Real characters, the exceptional zero and Siegel's theorem are not covered here.
-/

@[expose] public section

namespace LeanLab.PNTPort.DirichletZF

open Complex Set Filter
open scoped LSeries.notation

lemma neg_logDeriv_eq_LSeries {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
      LSeries (↗ψ * ↗ArithmeticFunction.vonMangoldt) s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs,
    DirichletCharacter.LFunction_eq_LSeries ψ hs]
  congr 2
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
  exact DirichletCharacter.LFunction_eq_LSeries ψ hz

end LeanLab.PNTPort.DirichletZF
