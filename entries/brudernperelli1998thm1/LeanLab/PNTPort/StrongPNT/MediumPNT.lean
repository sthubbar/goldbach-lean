module

public import Batteries.Tactic.Lemma
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.GCongr
public import LeanLab.PNTPort.StrongPNT.ZetaBounds
public import LeanLab.PNTPort.StrongPNT.ZetaConj
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Algebra.Group.Support
public import Mathlib.Analysis.MellinInversion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.NumberTheory.Chebyshev
import Mathlib

/-! Ported to LeanLab from PrimeNumberTheoremAnd commit c39a751132c88b6e8080b74c74023fd95b3d8be0,
   Apache License 2.0, original authors the PrimeNumberTheoremAnd project contributors.
   Changes: blueprint attributes and comments removed, import paths renamed, small fixes for
   Mathlib v4.35.0 listed in LeanLab/PNTPort/PLAN.md. This is reuse, not lab work. -/

@[expose] public section

set_option lang.lemmaCmd true

open Set Function Filter Complex Real

open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev


local notation (name := mellintransform2) "𝓜" => mellin

local notation "Λ" => vonMangoldt

local notation "ζ" => riemannZeta

local notation "ζ'" => deriv ζ

namespace Chebyshev

end Chebyshev

noncomputable abbrev ChebyshevPsi (x : ℝ) : ℝ :=
  Chebyshev.psi x


theorem LogDerivativeDirichlet (s : ℂ) (hs : 1 < s.re) :
    - deriv riemannZeta s / riemannZeta s = ∑' n, Λ n / (n : ℂ) ^ s := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]


open ComplexConjugate

open MeasureTheory

-- TODO: add to mathlib
attribute [fun_prop] Continuous.const_cpow

--open scoped ArithmeticFunction in
-- TODO : Move elsewhere (should be in Mathlib!) NOT NEEDED
open Filter Topology

-- `x * rexp (-c * (log x) ^ B)) = Real.exp (Real.log x - c * (Real.log x) ^ B))`
-- so if `B < 1`, the exponent goes to infinity
