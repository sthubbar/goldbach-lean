module

public import LeanLab.BHP1997.Route512TotientMean
public import LeanLab.ExceptionalSet.WeightedGallagher264
public import LeanLab.PNTSieve.BrunTitchmarsh
public import LeanLab.Perelli1996.Decomp582a
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
P0029 G. Bhowmik and L. Grimmelt 2026, "The exceptional set of the Goldbach problem",
arXiv 2607.27282 v2, 33 pages. Unit U-0959, run 20261018T1603Z-12862.

The paper is mostly a survey. Its new results are the fully explicit major arc formula of
Section 7, Proposition 7.5, and Theorem 8.2 of Section 8 on Siegel zeros under a sparse
Hardy-Littlewood hypothesis. It proves NO new exponent for the exceptional set: the best
exponent it states is Pintz's `|E(X)| < X^0.72`, p. 25, which the lab's Zhao 2025 bound
`X^{7/10}` already beats, see `zhao_beats_survey` below.

Every constant below was read on the rendered page images, 150 and 300 dpi.
AI-written Lean code, Claude, 2026-10-18. Checked only by the Lean kernel.
Binary Goldbach is OPEN. This entry keeps only the definitions of this file that the
Halupczok 2012 proofs use.
-/

@[expose] public section

namespace LeanLab.BhowmikGrimmelt2026

open Real Filter Topology MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## Basic objects -/

/-! ## Section 2: the Hardy-Littlewood conjecture -/

/-! ## Section 3: Hardy-Littlewood under a zero-free hypothesis -/

/-! ## Section 4: Siegel-Walfisz and Vinogradov -/

-- Proposition 4.1 is proved in Decomp84.lean with its original statement.

-- Lemma 4.2 with its original logarithm power nine is proved in Minor84.lean.

-- PROVED unconditional as `theorem43` in BhowmikGrimmelt2026/Discharged.lean, audit U-1058.

/-! ## Section 5: power saving -/

/-! ## Section 6: zero density and Pintz -/

/-! ## Section 7: a fully explicit formula -/

/-- Multiplicity of a zero, the analytic order of `L(s, χ)` at `ρ`. -/
noncomputable def mult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

/-! ## Section 8: a sparse Hardy-Littlewood conjecture and Siegel zeros -/

/-! ## PROVED: links to the lab and the paper's arithmetic -/

end LeanLab.BhowmikGrimmelt2026
